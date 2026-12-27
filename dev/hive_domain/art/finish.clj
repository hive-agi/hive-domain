(ns hive-domain.art.finish
  "Finishes the rendered pictures in GIMP, through hive-gimp: the bright cells
  bloom, the corners fall into the dark, and a little grain hides the bands of
  the night gradient.

  hive-gimp starts a headless GIMP when none is running. Run it with hive-gimp
  on the classpath, for example from its checkout:

    clojure -M -i <this file> -e '(hive-domain.art.finish/-main \"1600\" \"in.png\" \"out.png\")'

  The first argument is the width of the result in pixels. Paths are absolute."
  (:require [clojure.string :as str]
            [hive-gimp.core :as gimp]))

(def ^:private look
  "Bloom layers as [blur radius, black point, opacity], for a picture 3200 wide."
  {:bloom    [[10 0.62 30] [38 0.55 20] [140 0.40 20]]
   :vignette {:radius 1.6 :softness 0.9}
   :grain    0.012})

(defn- script
  "The Python that GIMP runs, one statement or block per string."
  [{:keys [bloom vignette grain]} width in out]
  [(str "from gi.repository import Gimp, Gegl, Gio\n"
        "img = Gimp.file_load(Gimp.RunMode.NONINTERACTIVE, Gio.File.new_for_path(" (pr-str in) "))\n"
        "base = img.get_layers()[0]\n"
        "k = img.get_width() / 3200.0\n"
        "def run(layer, name, **settings):\n"
        "    f = Gimp.DrawableFilter.new(layer, name, None)\n"
        "    c = f.get_config()\n"
        "    for key, value in settings.items():\n"
        "        c.set_property(key.replace('_', '-'), value)\n"
        "    f.update()\n"
        "    layer.merge_filter(f)\n"
        "def bloom(radius, black, opacity):\n"
        "    layer = base.copy()\n"
        "    img.insert_layer(layer, None, 0)\n"
        "    layer.levels(Gimp.HistogramChannel.VALUE, black, 1.0, True, 1.0, 0.0, 1.0, True)\n"
        "    run(layer, 'gegl:gaussian-blur', std_dev_x=radius * k, std_dev_y=radius * k)\n"
        "    layer.set_mode(Gimp.LayerMode.SCREEN)\n"
        "    layer.set_opacity(opacity)\n"
        (str/join (for [[radius black opacity] bloom]
                    (format "bloom(%s, %s, %s)\n" (double radius) (double black) (double opacity))))
        "flat = img.flatten()\n"
        "run(flat, 'gegl:vignette', radius=" (:radius vignette) ", softness=" (:softness vignette) ")\n"
        "img.scale(" width ", round(img.get_height() * " width " / img.get_width()))\n"
        "run(flat, 'gegl:noise-rgb', correlated=True, independent=False, linear=False, gaussian=True, "
        "red=" grain ", green=" grain ", blue=" grain ", alpha=0.0, seed=8)\n"
        "Gimp.file_save(Gimp.RunMode.NONINTERACTIVE, img, Gio.File.new_for_path(" (pr-str out) "), None)\n"
        "print('saved', img.get_width(), img.get_height())\n"
        "img.delete()\n")])

(defn finish!
  "Writes the finished picture of `in` to `out`, `width` pixels wide."
  [session width in out]
  (gimp/exec session (script look width in out) {:timeout-ms 180000}))

(defn -main [width & files]
  (let [session (gimp/connect)]
    (println "gimp:" (select-keys (gimp/heal! session) [:outcome :state]))
    (doseq [[in out] (partition 2 files)]
      (println out (finish! session (parse-long width) in out)))
    (shutdown-agents)))
