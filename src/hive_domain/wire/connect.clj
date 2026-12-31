(ns hive-domain.wire.connect
  "How an operation of a `hive-domain.wire.plan` crosses HTTP: a unary call of the
   Connect protocol with JSON.

     request   POST <:path of the operation>, content type application/json, the
               JSON text of the input message
     answer    200 and the JSON text of the output message, or the status of a
               code and {\"code\" \"not_found\" \"message\" \"..\"}

   The tables are those of https://connectrpc.com/docs/protocol, for every client
   and server to share.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def codes
  "Every code of a failed call with its HTTP status, in the order of the protocol."
  [["canceled" 499]
   ["unknown" 500]
   ["invalid_argument" 400]
   ["deadline_exceeded" 504]
   ["not_found" 404]
   ["already_exists" 409]
   ["permission_denied" 403]
   ["resource_exhausted" 429]
   ["failed_precondition" 400]
   ["aborted" 409]
   ["out_of_range" 400]
   ["unimplemented" 501]
   ["internal" 500]
   ["unavailable" 503]
   ["data_loss" 500]
   ["unauthenticated" 401]])

(def inferred
  "HTTP status -> the code of an answer that names none, such as one of a proxy.
   Any other status is \"unknown\"."
  (sorted-map 400 "internal"
              401 "unauthenticated"
              403 "permission_denied"
              404 "unimplemented"
              429 "unavailable"
              502 "unavailable"
              503 "unavailable"
              504 "unavailable"))
