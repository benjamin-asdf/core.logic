(ns clojure.core.logic.fd-signed-tests
  "FD over signed integers: every constraint, in every mode (each argument a
  ground number or a var with a domain), against brute force over the
  domains with Clojure arithmetic."
  (:refer-clojure :exclude [==])
  (:require [clojure.core.logic :refer :all :exclude [is]]
            [clojure.core.logic.fd :as fd]
            [clojure.test :refer [deftest is testing]]))

;; an argument: a ground number, or a var with a domain given by its values
(def arg-kinds
  [{:ground -3} {:ground 0} {:ground 2}
   {:dom (fd/interval -4 4) :vals (range -4 5)}
   {:dom (fd/domain -3 -1 0 2 4) :vals [-3 -1 0 2 4]}
   {:dom (fd/interval -6 -2) :vals (range -6 -1)}])

(defn- vals-of [k] (if (contains? k :ground) [(:ground k)] (:vals k)))

(defn- fd-answers
  "All answers [u v w] (or [u v]) of goal-fn over args of the given kinds;
  domains are given before the constraint or after it."
  [goal-fn kinds dom-first?]
  (set (run* [q]
             (let [xs (mapv (fn [k] (if (contains? k :ground) (:ground k) (lvar))) kinds)
                   doms (everyg identity (for [[x k] (map vector xs kinds) :when (lvar? x)]
                                (fd/in x (:dom k))))]
               (all
                (if dom-first? doms succeed)
                (apply goal-fn xs)
                (if dom-first? succeed doms)
                (== q xs))))))

(defn- brute-answers [pred kinds]
  (set (for [t (reduce (fn [acc k] (for [a acc v (vals-of k)] (conj a v))) [[]] kinds)
             :when (apply pred t)]
         t)))

(defn- check-all [nm goal-fn pred arity]
  (doseq [kinds (reduce (fn [acc _] (for [a acc k arg-kinds] (conj a k))) [[]] (range arity))
          dom-first? [true false]]
    (let [want (brute-answers pred kinds)
          got (fd-answers goal-fn kinds dom-first?)]
      (is (= want got)
          (str nm " " (mapv #(if (contains? % :ground) (:ground %) (pr-str (:dom %))) kinds)
               (if dom-first? " domains first" " constraint first"))))))

(deftest test-signed-domains
  (is (= (run* [q] (fd/in q (fd/interval -4 4))) (range -4 5)))
  (is (= (run* [q] (fd/in q (fd/interval -6 -2))) (range -6 -1)))
  (is (= (run* [q] (fd/in q (fd/domain -3 -1 0 2))) '(-3 -1 0 2)))
  (is (= (run* [q] (fd/in q (fd/interval -4 4)) (fd/!= q 0) (fd/!= q -2))
         '(-4 -3 -1 1 2 3 4)))
  (testing "an empty interval is no domain"
    (is (nil? (fd/interval 3 2)))
    (is (= (run* [q] (fd/in q (fd/interval -2 2)) (fd/in q (fd/interval 3 5))) ()))))

(deftest test-signed-plus
  (check-all "fd/+" fd/+ (fn [u v w] (= (+ u v) w)) 3))

(deftest test-signed-minus
  (check-all "fd/-" fd/- (fn [u v w] (= (- u v) w)) 3))

(deftest test-signed-times
  (check-all "fd/*" fd/* (fn [u v w] (= (* u v) w)) 3))

(deftest test-signed-compare
  (check-all "fd/<=" fd/<= <= 2)
  (check-all "fd/<" fd/< < 2)
  (check-all "fd/>" fd/> > 2)
  (check-all "fd/>=" fd/>= >= 2)
  (check-all "fd/==" fd/== = 2)
  (check-all "fd/!=" fd/!= not= 2))

(deftest test-signed-distinct
  (is (= (set (run* [q] (fresh [a b c]
                               (fd/in a b c (fd/interval -1 1))
                               (fd/distinct [a b c])
                               (== q [a b c]))))
         (set (for [a [-1 0 1] b [-1 0 1] c [-1 0 1] :when (distinct? a b c)] [a b c])))))

(deftest test-signed-eq
  (is (= (set (run* [q] (fresh [x y]
                               (fd/in x y (fd/interval -5 5))
                               (fd/eq (= (+ (* x x) y) 3) (= (- x y) 1))
                               (== q [x y]))))
         (set (for [x (range -5 6) y (range -5 6)
                    :when (and (= (+ (* x x) y) 3) (= (- x y) 1))] [x y])))))
