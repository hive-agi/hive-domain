(ns hive-domain.glue.fault
  "Which throwables the glue driver and its host contain, and which they pass on.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn fatal?
  "Errors the process must see. A StackOverflowError belongs to the call that
   ran too deep: the stack is free again once it is caught."
  [error]
  (and (instance? VirtualMachineError error) (not (instance? StackOverflowError error))))

(defn contained
  "`(f)`, or `fallback` when it throws anything that is not `fatal?`. An
   interrupt stays set on the thread."
  [fallback f]
  (try (f)
       (catch InterruptedException _
         (.interrupt (Thread/currentThread))
         fallback)
       (catch Throwable error
         (if (fatal? error) (throw error) fallback))))
