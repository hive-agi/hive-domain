(ns hive-domain.art.domain
  "The hive-domain picture, drawn from data.

  A domain is a closed space in which the rules of its maker always hold. Here
  the shell is honeycomb, and everything inside it is in order. The figure of
  eight in the middle is the waggle dance, read as a state machine and as the
  wings of a bee. Outside is noise. The dark shard is a counterexample: it stops
  at the shell, and the cells around it heat up, which is how bees kill a hornet.

  `scene` is pure and answers an SVG string. Run it with babashka:

    bb dev/hive_domain/art/domain.clj doc/art"
  (:require [clojure.java.io :as io]
            [clojure.string :as str]))

;; ---------------------------------------------------------------------------
;; Numbers and colours

(def ^:private tau (* 2 Math/PI))

(defn- clamp [lo hi x] (max lo (min hi x)))

(defn- lerp [a b t] (+ a (* t (- b a))))

(defn- rgb [hex]
  (mapv #(Integer/parseInt (subs hex % (+ % 2)) 16) [1 3 5]))

(defn- mix
  "The colour between hex colours `a` and `b`, at `t` in [0, 1]."
  [a b t]
  (apply format "#%02x%02x%02x"
         (map #(int (Math/round (double (lerp %1 %2 (clamp 0 1 t))))) (rgb a) (rgb b))))

(defn- ramp
  "The colour at `t` in [0, 1] along evenly spaced hex `stops`."
  [stops t]
  (let [x (* (clamp 0 1 t) (dec (count stops)))
        i (min (int x) (- (count stops) 2))]
    (mix (nth stops i) (nth stops (inc i)) (- x i))))

(def ^:private honey ["#3d1c04" "#8a4708" "#d98412" "#ffc65a" "#ffe9b8"])
(def ^:private heat ["#ff7a1a" "#ffb347" "#fff4d6"])

;; ---------------------------------------------------------------------------
;; SVG

(defn- n [x] (format "%.2f" (double x)))

(defn- attrs [m]
  (str/join (for [[k v] m :when (some? v)]
              (str " " (name k) "=\"" (if (number? v) (n v) v) "\""))))

(defn- el [tag m & body]
  (if (seq body)
    (str "<" (name tag) (attrs m) ">" (str/join (flatten body)) "</" (name tag) ">\n")
    (str "<" (name tag) (attrs m) "/>\n")))

(defn- path-d
  "Path data through `points`; closed unless `open?`."
  ([points] (path-d points false))
  ([points open?]
   (str "M" (str/join "L" (map (fn [[x y]] (str (n x) " " (n y))) points))
        (when-not open? "Z"))))

(defn- poly [points m] (el :path (assoc m :d (path-d points))))
(defn- line [points m] (el :path (merge {:fill "none"} m {:d (path-d points true)})))

(defn- hexagon
  "Six corners around [cx cy] at radius `r`, turned by `turn` radians."
  [[cx cy] r turn]
  (for [k (range 6) :let [a (+ turn (* k (/ tau 6)))]]
    [(+ cx (* r (Math/cos a))) (+ cy (* r (Math/sin a)))]))

(defn- gradient [id [cx cy r] stops]
  (el :radialGradient {:id id :gradientUnits "userSpaceOnUse" :cx cx :cy cy :r r}
      (for [[offset colour opacity] stops]
        (el :stop {:offset offset :stop-color colour :stop-opacity opacity}))))

;; ---------------------------------------------------------------------------
;; The shell: a flat comb wrapped on a sphere

(def ^:private cell-angle "Radius of one cell on the unit sphere, in radians." 0.118)

(defn- on-sphere
  "Wraps the flat point [u v] on the unit sphere, keeping its distance from the
  pole, then turns the pole up and to the left of the viewer."
  [[u v]]
  (let [rho (Math/hypot u v)
        phi (Math/atan2 v u)
        x   (* (Math/sin rho) (Math/cos phi))
        y   (* (Math/sin rho) (Math/sin phi))
        z   (Math/cos rho)
        [a b] [0.30 0.24]
        [y z] [(- (* y (Math/cos a)) (* z (Math/sin a))) (+ (* y (Math/sin a)) (* z (Math/cos a)))]
        [x z] [(+ (* x (Math/cos b)) (* z (Math/sin b))) (- (* z (Math/cos b)) (* x (Math/sin b)))]]
    [x y z]))

(defn- comb
  "Cells of the shell that face the viewer: {:centre [x y z] :corners [[x y z] ..]}."
  []
  (for [q (range -20 21) r (range -20 21)
        :let [c [(* cell-angle 1.5 q) (* cell-angle (Math/sqrt 3) (+ r (/ q 2.0)))]
              [_ _ z :as centre] (on-sphere c)]
        :when (and (< (Math/hypot (first c) (second c)) 2.0) (> z -0.02))]
    {:centre centre :corners (mapv on-sphere (hexagon c (* 0.915 cell-angle) 0))}))

(defn- shell
  "The honeycomb: clear in front, bright at the rim, white-hot around `contact`,
  the unit vector where the counterexample is stopped."
  [[cx cy] radius contact]
  (for [{[x y z :as centre] :centre corners :corners} (sort-by (comp last :centre) (comb))
        :let [near  (reduce + (map * centre contact))
              hot   (Math/exp (- (/ (Math/pow (Math/acos (clamp -1 1 near)) 2) 0.085)))
              rim   (Math/pow (- 1 (clamp 0 1 z)) 1.35)
              lift  (+ 1 (* 0.075 hot))
              at    (fn [[x y _]] [(+ cx (* radius lift x)) (+ cy (* radius lift y))])
              light (clamp 0 1 (+ 0.12 (* 0.95 rim) (* -0.16 (+ x y))))
              fill  (mix (ramp honey light) (ramp heat hot) (clamp 0 1 (* 1.5 hot)))]]
    (poly (map at corners)
          {:fill fill
           :fill-opacity (clamp 0.03 0.97 (+ 0.03 (* 1.15 rim) hot))
           :stroke (mix "#ffcf70" "#fff4d6" hot)
           :stroke-width (+ 0.7 (* 0.8 hot))
           :stroke-opacity (clamp 0.16 0.95 (+ 0.16 (* 0.55 rim) hot))})))

(defn- arriving
  "Cells still flying in to close the shell, on a spiral that leaves it at `from`."
  [^java.util.Random rnd [cx cy] radius from]
  (for [i (range 70)
        :let [t     (/ i 70.0)
              a     (+ from (* 2.3 t) (* 0.05 (- (.nextDouble rnd) 0.5)))
              r     (* radius (+ 1.09 (* 0.50 (Math/pow t 1.5)) (* (+ 0.03 (* 0.30 t)) (.nextDouble rnd))))
              size  (* radius 0.062 (- 1.0 (* 0.7 t)) (+ 0.45 (* 0.55 (.nextDouble rnd))))
              c     [(+ cx (* r (Math/cos a))) (+ cy (* r (Math/sin a)))]]]
    (poly (hexagon c size (* t 2.4))
          {:fill (ramp honey (- 0.85 (* 0.6 t)))
           :fill-opacity (* 0.9 (- 1 (* 0.85 t)))
           :stroke "#ffcf70" :stroke-width 0.7 :stroke-opacity (* 0.6 (- 1 t))})))

;; ---------------------------------------------------------------------------
;; Inside: the floor, the seal, the dance

(defn- wing-point
  "A point of the figure of eight at `t`: half width `a`, half height `b`, the
  outer ends lifted as wings are."
  [[cx cy] a b t]
  (let [d (+ 1 (Math/pow (Math/sin t) 2))
        x (/ (Math/cos t) d)
        y (/ (* (Math/sin t) (Math/cos t)) d)]
    [(+ cx (* a x)) (+ cy (* b 2.4 y) (* -0.42 a (Math/pow (Math/abs x) 1.7)))]))

(defn- bee
  "The body, where the two halves of the dance cross: a head, a thorax and a
  striped abdomen that ends in a sting. `u` is its scale."
  [[cx cy] u]
  (let [at     (fn [[x y]] [(+ cx (* u x)) (+ cy (* u y))])
        band   (fn [y0 w0 y1 w1 fill]
                 (poly (map at [[(- w0) y0] [w0 y0] [w1 y1] [(- w1) y1]]) {:fill fill}))
        widths [15 23 26.5 25.5 21 14 5.5]]
    (concat
     (for [s [-1 1]]
       (line (for [i (range 13) :let [t (/ i 12.0)]]
               (at [(* s (+ 4 (* 23 (Math/pow t 1.6)))) (- -52 (* 34 t))]))
             {:stroke "#ffe0a0" :stroke-width (* 2.2 u) :stroke-linecap "round"}))
     [(poly (map at (hexagon [0 -46] 13 0)) {:fill "#fff1cf"})
      (poly (map at (hexagon [0 -20] 19 (/ tau 12))) {:fill "#ffab24"})
      (band -5 7 3.5 10 "#fff1cf")]
     (for [[i [w0 w1]] (map-indexed vector (partition 2 1 widths))
           :let [y (+ 3 (* 13.5 i))]]
       (band y w0 (+ y 10.5) (lerp w0 w1 0.8) (if (even? i) "#fff1cf" "#ffab24")))
     [(poly (map at [[-3.6 85] [3.6 85] [0 100]]) {:fill "#fff1cf"})])))

(defn- dance
  "The waggle dance: nested figures of eight, states as cells, moves as arrows."
  [[cx cy :as c] size]
  (let [curve (fn [k] (for [i (range 241)] (wing-point c (* k size) (* k 0.62 size) (* tau (/ i 240.0)))))
        state (fn [t] (wing-point c size (* 0.62 size) t))]
    (concat
     [(poly (curve 1.0) {:fill "url(#wing)" :stroke "none"})]
     (for [[k w o] [[1.0 3.4 1.0] [0.86 1.5 0.65] [0.72 1.1 0.45] [0.58 0.8 0.32] [0.44 0.6 0.22]]]
       (line (curve k) {:stroke (mix "#ffb638" "#fff1cf" k) :stroke-width w :stroke-opacity o
                        :stroke-linejoin "round"}))
     (for [i (range 8)
           :let [t (* tau (/ (+ i 0.5) 8)) [x0 y0] (state (+ t 0.36)) [x1 y1] (state (+ t 0.40))
                 a (Math/atan2 (- y1 y0) (- x1 x0))]]
       (poly (for [[r da] [[9 0] [7 2.5] [2.5 Math/PI] [7 -2.5]]]
               [(+ x1 (* r (Math/cos (+ a da)))) (+ y1 (* r (Math/sin (+ a da))))])
             {:fill "#fff1cf"}))
     (for [i (range 8) :let [p (state (* tau (/ (+ i 0.5) 8)))]]
       (str (poly (hexagon p 11.5 (/ tau 12)) {:fill "#1a0d03" :stroke "#ffe0a0" :stroke-width 2.2})
            (poly (hexagon p 5 (/ tau 12)) {:fill "#ffd070"})))
     (bee c (/ size 144.0)))))

(defn- floor
  "Rings of still water under the dance."
  [[cx cy] radius]
  (for [i (range 1 9) :let [k (/ i 8.0)]]
    (el :ellipse {:cx cx :cy (+ cy (* 0.50 radius)) :rx (* 0.80 radius k) :ry (* 0.17 radius k)
                  :fill (if (= i 1) "#ffc65a" "none") :fill-opacity 0.35
                  :stroke "#ffc65a" :stroke-width (lerp 1.6 0.6 k) :stroke-opacity (lerp 0.55 0.10 k)})))

(defn- seal
  "The closed ring: a tick for each law, and six that hold the space open."
  [[cx cy] radius]
  (concat
   (for [[k w o] [[0.735 1.2 0.55] [0.775 0.6 0.35]]]
     (el :circle {:cx cx :cy cy :r (* radius k) :fill "none" :stroke "#ffd88a" :stroke-width w :stroke-opacity o}))
   (for [i (range 72)
         :let [a (* tau (/ i 72.0)) long? (zero? (mod i 12)) k (if long? 0.70 0.752)]]
     (line (for [r [k 0.775]] [(+ cx (* radius r (Math/cos a))) (+ cy (* radius r (Math/sin a)))])
           {:stroke "#ffd88a" :stroke-width (if long? 2.4 0.8) :stroke-opacity (if long? 0.9 0.45)}))))

;; ---------------------------------------------------------------------------
;; Outside: noise, and the counterexample

(defn- noise
  "Broken cells with no order between them. None falls in the space of the domain."
  [^java.util.Random rnd w h [cx cy] radius quiet]
  (for [_ (range 230)
        :let [x (* w (.nextDouble rnd)) y (* h (.nextDouble rnd))
              r (* radius (+ 0.05 (* 0.15 (.nextDouble rnd))))
              turn (* tau (.nextDouble rnd))
              sides (+ 2 (.nextInt rnd 3))
              dim (if (quiet x y) 0.28 1.0)
              strength (* dim (+ 0.10 (* 0.42 (.nextDouble rnd))))]
        :when (> (Math/hypot (- x cx) (- y cy)) (* 1.16 radius))]
    (if (zero? (.nextInt rnd 4))
      (poly (take 3 (hexagon [x y] (* 0.7 r) turn)) {:fill "#4a3aa8" :fill-opacity (* 0.6 strength)})
      (line (take (inc sides) (hexagon [x y] r turn))
            {:stroke (mix "#3a2f86" "#8c7bff" (.nextDouble rnd)) :stroke-width (+ 0.6 (.nextDouble rnd))
             :stroke-opacity strength}))))

(defn- counterexample
  "A hornet made of shards. `tip` is where it is stopped, `aim` its heading."
  [[tx ty] aim size]
  (let [at (fn [[f s]] ; forward and sideways, in body lengths
             (let [f (* size f) s (* size s)]
               [(+ tx (- (* f (Math/cos aim)) (* s (Math/sin aim))))
                (+ ty (+ (* f (Math/sin aim)) (* s (Math/cos aim))))]))
        shard (fn [points m] (poly (map at points)
                                   (merge {:fill "#0a0716" :stroke "#9a86ff" :stroke-width 1.6
                                           :stroke-linejoin "round"} m)))
        both (fn [points] [points (map (fn [[f s]] [f (- s)]) points)])]
    (concat
     (for [[s l o] [[-0.34 1.5 0.5] [-0.20 2.1 0.35] [0.0 2.5 0.5] [0.17 1.9 0.35] [0.31 1.4 0.5]]]
       (line (map at [[-1.15 s] [(- -1.15 l) (* 1.25 s)]]) {:stroke "#7d68ff" :stroke-width 1.3 :stroke-opacity o}))
     (for [w (both [[-0.34 0.07] [-0.62 0.62] [-1.32 0.86] [-0.98 0.40]])]
       (shard w {:fill "#2a1f66" :fill-opacity 0.72}))
     (for [w (both [[-0.46 0.07] [-0.95 0.34] [-1.42 0.40] [-1.00 0.14]])]
       (shard w {:fill "#1b1447" :fill-opacity 0.8}))
     (for [[f half] [[-0.55 0.15] [-0.72 0.165] [-0.89 0.14] [-1.05 0.10]]]
       (shard [[f 0] [(- f 0.05) half] [(- f 0.19) (* 0.78 half)] [(- f 0.13) 0]
               [(- f 0.19) (* -0.78 half)] [(- f 0.05) (- half)]] {}))
     [(shard [[-1.18 0.045] [-1.48 0] [-1.18 -0.045]] {:fill "#9a86ff"})
      (shard [[-0.22 0] [-0.30 0.13] [-0.48 0.13] [-0.56 0] [-0.48 -0.13] [-0.30 -0.13]] {})
      (shard [[-0.03 0] [-0.10 0.12] [-0.24 0.10] [-0.27 0] [-0.24 -0.10] [-0.10 -0.12]] {})]
     (for [jaw (both [[-0.07 0.09] [0.04 0.075] [0.0 0.02]])] (shard jaw {:fill "#9a86ff"}))
     (for [eye (both [[-0.10 0.045] [-0.15 0.095] [-0.20 0.06]])]
       (shard eye {:fill "#ff5a2a" :stroke "none"})))))

(defn- impact
  "The shell answers: broken arcs around the point of contact, and sparks."
  [^java.util.Random rnd [tx ty] aim radius]
  (concat
   (for [[k o] [[0.20 0.95] [0.29 0.6] [0.40 0.35] [0.53 0.18]]
         [from to] [[-1.45 -0.42] [0.42 1.45]]]
     (line (for [i (range 25) :let [a (+ aim Math/PI (lerp from to (/ i 24.0)))]]
             [(+ tx (* k radius (Math/cos a))) (+ ty (* k radius (Math/sin a)))])
           {:stroke (mix "#fff0c8" "#ff7a1a" (* 1.8 k)) :stroke-width (- 3.2 (* 4 k)) :stroke-opacity o
            :stroke-linecap "round"}))
   (for [_ (range 46)
         :let [a (+ aim Math/PI (* 3.0 (- (.nextDouble rnd) 0.5)))
               r (* radius (+ 0.06 (* 0.50 (.nextDouble rnd))))
               l (* radius (+ 0.02 (* 0.07 (.nextDouble rnd))))]]
     (line (for [d [r (+ r l)]] [(+ tx (* d (Math/cos a))) (+ ty (* d (Math/sin a)))])
           {:stroke (ramp heat (.nextDouble rnd)) :stroke-width (+ 0.8 (* 1.4 (.nextDouble rnd)))
            :stroke-opacity (- 0.95 (* 1.3 (/ r radius))) :stroke-linecap "round"}))))

;; ---------------------------------------------------------------------------
;; The scene

(defn- wordmark [{:keys [x y size]}]
  (el :text {:x x :y y :font-family "Montserrat, sans-serif" :font-size size
             :font-weight 600 :letter-spacing (* -0.015 size) :fill "#f8ead0"}
      "hive" (str/trim-newline (el :tspan {:fill "#ffb02e"} "-")) "domain"))

(defn scene
  "The picture as an SVG string. `:centre` and `:radius` place the domain,
  `:contact` is the screen angle at which the counterexample is stopped, and
  `:title`, when given, is {:x :y :size}."
  [{:keys [width height centre radius contact title seed] :or {seed 8}}]
  (let [rnd     (java.util.Random. seed)
        [cx cy] centre
        depth   0.30 ; the contact lies a little in front of the rim
        flat    (Math/sqrt (- 1 (* depth depth)))
        unit    [(* flat (Math/cos contact)) (* flat (Math/sin contact)) depth]
        aim     (+ contact Math/PI)
        tip     [(+ cx (* 1.07 radius (Math/cos contact))) (+ cy (* 1.07 radius (Math/sin contact)))]
        quiet   (if title
                  (fn [x y] (and (< x (- cx (* 1.25 radius))) (< (* 0.24 height) y (* 0.80 height))))
                  (constantly false))]
    (str
     "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"" width "\" height=\"" height
     "\" viewBox=\"0 0 " width " " height "\">\n"
     (el :defs {}
         (gradient "night" [cx cy (* 0.75 width)] [[0 "#1c0f08" 1] [0.35 "#0d0913" 1] [1 "#05040b" 1]])
         (gradient "halo" [cx cy (* 1.75 radius)] [[0 "#ff9d1e" 0.55] [0.5 "#ff8a14" 0.30] [0.72 "#c4560a" 0.10] [1 "#c4560a" 0]])
         (gradient "inside" [cx (- cy (* 0.05 radius)) radius] [[0 "#a4560c" 1] [0.32 "#4e2406" 1] [0.75 "#170a04" 1] [1 "#0c0603" 1]])
         (gradient "wing" [cx cy (* 0.62 radius)] [[0 "#ffe2a0" 0.50] [0.6 "#ffb638" 0.20] [1 "#ffb638" 0.06]]))
     (el :rect {:width width :height height :fill "url(#night)"})
     (str/join (noise rnd width height centre radius quiet))
     (el :circle {:cx cx :cy cy :r (* 1.75 radius) :fill "url(#halo)"})
     (str/join (arriving rnd centre radius (+ contact 2.35)))
     (el :circle {:cx cx :cy cy :r (* 0.995 radius) :fill "url(#inside)"})
     (str/join (floor centre radius))
     (str/join (seal centre radius))
     (str/join (dance [cx (- cy (* 0.02 radius))] (* 0.56 radius)))
     (str/join (shell centre radius unit))
     (str/join (counterexample tip aim (* 0.56 radius)))
     (str/join (impact rnd tip aim radius))
     (when title (wordmark title))
     "</svg>\n")))

(def pictures
  "File name and layout of each picture."
  {"domain-banner.svg" {:width 1600 :height 640 :centre [1140 330] :radius 258 :contact -2.62
                        :title {:x 84 :y 376 :size 94}}
   "domain-mark.svg"   {:width 1024 :height 1024 :centre [572 572] :radius 350 :contact -2.36}})

(defn -main [& [dir]]
  (doseq [[file layout] pictures :let [out (io/file (or dir "doc/art") file)]]
    (io/make-parents out)
    (spit out (scene layout))
    (println (str out) (.length out) "bytes")))

(when (= *file* (System/getProperty "babashka.file"))
  (apply -main *command-line-args*))
