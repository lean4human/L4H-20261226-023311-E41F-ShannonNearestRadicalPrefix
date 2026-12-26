import Target

private def aSeq (n : ℕ) : ℕ :=
  radicalTerms.getD (n - 1) 0

private def primes128 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || decide (p % d ≠ 0))

private theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : Nat.Prime p := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm2 hmp hdvd => ?_⟩
  have hm := h.2 m (List.mem_range.mpr hmp)
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hm
  rcases hm with hlt | hmod
  · exact absurd hm2 (Nat.not_le.mpr hlt)
  · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private theorem primes128_nodup : primes128.Nodup := by decide

private theorem primes128_prime : ∀ p ∈ primes128, Nat.Prime p := by
  have hall : primes128.all isPrimeB = true := by decide
  rw [List.all_eq_true] at hall
  exact fun p hp => isPrimeB_sound p (hall p hp)

private def pfList (m : ℕ) : List ℕ :=
  primes128.filter (fun p => decide (m % p = 0))

private def radPair (u v : ℕ) : ℕ :=
  (primes128.filter (fun p => decide (u % p = 0) || decide (v % p = 0))).prod

private theorem pfList_dvd_pow :
    (List.range 129).all (fun m => decide (m = 0) || decide (m ∣ (pfList m).prod ^ 7)) = true := by
  decide

private theorem pfList_dvd_pow_of {m : ℕ} (hm0 : 0 < m) (hm : m ≤ 128) :
    m ∣ (pfList m).prod ^ 7 := by
  have h := List.all_eq_true.mp pfList_dvd_pow m (List.mem_range.mpr (Nat.lt_succ_of_le hm))
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with rfl | hdvd
  · omega
  · exact hdvd

private theorem prime_dvd_list_prod {q : ℕ} (hq : Nat.Prime q) :
    ∀ l : List ℕ, q ∣ l.prod → ∃ p ∈ l, q ∣ p
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.eq_one_of_dvd_one h) hq.ne_one
  | a :: t, h => by
    simp only [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha | ht
    · exact ⟨a, List.mem_cons_self, ha⟩
    · rcases prime_dvd_list_prod hq t ht with ⟨p, hp, hqp⟩
      exact ⟨p, List.mem_cons_of_mem a hp, hqp⟩

private theorem prime_mem_pfList {m q : ℕ} (hm0 : 0 < m) (hm : m ≤ 128)
    (hq : Nat.Prime q) (hqm : q ∣ m) : q ∈ pfList m := by
  have hdvd : m ∣ (pfList m).prod ^ 7 := pfList_dvd_pow_of hm0 hm
  have hqpow : q ∣ (pfList m).prod ^ 7 := Nat.dvd_trans hqm hdvd
  have hqprod : q ∣ (pfList m).prod := hq.dvd_of_dvd_pow hqpow
  rcases prime_dvd_list_prod hq (pfList m) hqprod with ⟨p, hp, hqp⟩
  have hp_prime : Nat.Prime p := primes128_prime p (List.mem_of_mem_filter hp)
  have hpeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
  rw [hpeq]
  exact hp

private theorem edgeRad_eq_radPair {u v : ℕ} (hu0 : 0 < u) (hu : u ≤ 128)
    (hv0 : 0 < v) (hv : v ≤ 128) : edgeRad u v = radPair u v := by
  unfold edgeRad radPair
  let L := primes128.filter (fun p => decide (u % p = 0) || decide (v % p = 0))
  have hLnd : L.Nodup := primes128_nodup.filter _
  have hset : (u * v).primeFactors = L.toFinset := by
    ext q
    rw [Nat.mem_primeFactors, List.mem_toFinset]
    constructor
    · rintro ⟨hq, hquv, _⟩
      rcases hq.dvd_mul.mp hquv with hqu | hqv
      · have hmem := prime_mem_pfList hu0 hu hq hqu
        rw [pfList, List.mem_filter] at hmem
        exact List.mem_filter.mpr ⟨hmem.1, Bool.or_eq_true_iff.mpr (Or.inl hmem.2)⟩
      · have hmem := prime_mem_pfList hv0 hv hq hqv
        rw [pfList, List.mem_filter] at hmem
        exact List.mem_filter.mpr ⟨hmem.1, Bool.or_eq_true_iff.mpr (Or.inr hmem.2)⟩
    · intro hmem
      rw [List.mem_filter] at hmem
      have hq : Nat.Prime q := primes128_prime q hmem.1
      have huv0 : u * v ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hu0) (Nat.ne_of_gt hv0)
      rcases Bool.or_eq_true_iff.mp hmem.2 with hqu | hqv
      · exact ⟨hq, dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hqu)) v, huv0⟩
      · exact ⟨hq, dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hqv)) u, huv0⟩
  rw [hset, List.prod_toFinset _ hLnd, List.map_id']

private def edgeRadSeq : List ℕ :=
  [2, 6, 30, 10, 14, 42, 66, 110, 130, 78, 102, 34, 38, 114, 138, 506, 462, 210, 70, 35, 15, 105, 21, 33, 330, 390, 195, 255, 969, 570, 870, 406, 182, 806, 62, 74, 222, 246, 410, 190, 1482, 546, 1806, 946, 1034, 2162, 690, 930, 186, 174, 87, 69, 1518, 1122, 1190, 910, 715, 165, 285, 1615, 170, 510, 1326, 1378, 318]

private def radOptB (n x : ℕ) : Bool :=
  let u := aSeq (n - 1)
  if decide (0 < x) && decide (1 < Nat.gcd x u) &&
     (List.range (n - 1)).all (fun j => decide (aSeq (j + 1) ≠ x)) then
    let r := radPair x u
    (List.range (n - 2)).all (fun j => decide (r ≠ edgeRadSeq.getD j 0))
  else
    false

private theorem aSeq_bounds_all :
    (List.range 67).all (fun n => decide (n = 0) || (decide (0 < aSeq n) && decide (aSeq n ≤ 128))) = true := by
  decide

private theorem aSeq_bounds {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 66) :
    0 < aSeq n ∧ aSeq n ≤ 128 := by
  have h := List.all_eq_true.mp aSeq_bounds_all n (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with rfl | hb
  · omega
  · exact hb

private theorem edgeRadSeq_getD_all :
    (List.range 65).all (fun j => decide (edgeRadSeq.getD j 0 = radPair (aSeq (j + 1)) (aSeq (j + 2)))) = true := by
  decide

private theorem edgeRadSeq_getD_eq {j : ℕ} (hj : j < 65) :
    edgeRadSeq.getD j 0 = radPair (aSeq (j + 1)) (aSeq (j + 2)) := by
  have h := List.all_eq_true.mp edgeRadSeq_getD_all j (List.mem_range.mpr hj)
  exact of_decide_eq_true h

private theorem radOptB_iff {n x : ℕ} (hn3 : 3 ≤ n) (hn66 : n ≤ 66)
    (hx0 : 0 < x) (hx128 : x ≤ 128) :
    radOptB n x = true ↔ radicalOption aSeq n x := by
  have hu_b := aSeq_bounds (n := n - 1) (by omega) (by omega)
  unfold radOptB radicalOption
  simp only [Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨hxpos, hgcd⟩, hne⟩, hrad⟩
    refine ⟨hxpos, ?_, hgcd, ?_⟩
    · intro j hj1 hjn
      have := hne (j - 1) (by omega)
      have hj : j - 1 + 1 = j := by omega
      rwa [hj] at this
    · intro j hj1 hjn
      have hjb1 := aSeq_bounds (n := j) hj1 (by omega)
      have hjb2 := aSeq_bounds (n := j + 1) (by omega) (by omega)
      rw [edgeRad_eq_radPair hx0 hx128 hu_b.1 hu_b.2,
          edgeRad_eq_radPair hjb1.1 hjb1.2 hjb2.1 hjb2.2]
      have h1 := hrad (j - 1) (by omega)
      have h2 := edgeRadSeq_getD_eq (j := j - 1) (by omega)
      have hj1' : j - 1 + 1 = j := by omega
      have hj2' : j - 1 + 2 = j + 1 := by omega
      rw [h2, hj1', hj2'] at h1
      exact h1
  · rintro ⟨hxpos, hne, hgcd, hrad⟩
    refine ⟨⟨⟨hxpos, hgcd⟩, fun j hj => hne (j + 1) (by omega) (by omega)⟩, ?_⟩
    intro j hj
    have hjb1 := aSeq_bounds (n := j + 1) (by omega) (by omega)
    have hjb2 := aSeq_bounds (n := j + 2) (by omega) (by omega)
    have h1 := hrad (j + 1) (by omega) (by omega)
    rw [edgeRad_eq_radPair hx0 hx128 hu_b.1 hu_b.2,
        edgeRad_eq_radPair hjb1.1 hjb1.2 hjb2.1 hjb2.2] at h1
    have h2 := edgeRadSeq_getD_eq (j := j) (by omega)
    rw [h2]
    exact h1

private theorem step_valid_all :
    (List.range 67).all (fun n => decide (n < 3) || radOptB n (aSeq n)) = true := by
  decide

private def checkMinN (n : ℕ) : Bool :=
  let u := aSeq (n - 1)
  let an := aSeq n
  let d0 := Nat.dist an u
  (List.range (d0 + 1)).all (fun d =>
    let okLo :=
      if decide (d ≤ u) && decide (0 < u - d) &&
         (decide (d < d0) || decide (u - d < an))
      then !(radOptB n (u - d))
      else true
    let okHi :=
      if decide (0 < u + d) &&
         (decide (d < d0) || decide (u + d < an))
      then !(radOptB n (u + d))
      else true
    okLo && okHi)

private theorem step_minimal_all :
    (List.range 67).all (fun n => decide (n < 3) || checkMinN n) = true := by
  decide

private theorem step_upper_bound_all :
    (List.range 67).all (fun n =>
      decide (n < 3) ||
      decide (aSeq (n - 1) + Nat.dist (aSeq n) (aSeq (n - 1)) ≤ 128)) = true := by
  decide

private theorem terms_match :
    ∀ i : Fin radicalTerms.length, aSeq (i.val + 1) = radicalTerms.get i := by
  decide

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨aSeq, ?_, terms_match⟩
  refine ⟨rfl, rfl, ?_⟩
  intro n hn3 hnN
  have hn66 : n ≤ 66 := hnN
  have ha_b := aSeq_bounds (n := n) (by omega) hn66
  have hval : radOptB n (aSeq n) = true := by
    have h := List.all_eq_true.mp step_valid_all n (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hlt | hok
    · omega
    · exact hok
  have hub : aSeq (n - 1) + Nat.dist (aSeq n) (aSeq (n - 1)) ≤ 128 := by
    have h := List.all_eq_true.mp step_upper_bound_all n (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with hlt | hok
    · omega
    · exact hok
  refine ⟨(radOptB_iff hn3 hn66 ha_b.1 ha_b.2).mp hval, ?_⟩
  intro x hopt
  by_cases hlt : Nat.dist (aSeq n) (aSeq (n - 1)) < Nat.dist x (aSeq (n - 1))
  · exact Or.inl hlt
  · have hle : Nat.dist x (aSeq (n - 1)) ≤ Nat.dist (aSeq n) (aSeq (n - 1)) := Nat.not_lt.mp hlt
    have hdist_le : x ≤ aSeq (n - 1) + Nat.dist x (aSeq (n - 1)) := by
      unfold Nat.dist
      omega
    have hx128 : x ≤ 128 := Nat.le_trans hdist_le (Nat.le_trans (Nat.add_le_add_left hle _) hub)
    have hoptB : radOptB n x = true := (radOptB_iff hn3 hn66 hopt.1 hx128).mpr hopt
    have hmin_n := List.all_eq_true.mp step_minimal_all n (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, decide_eq_true_eq] at hmin_n
    have hchk : checkMinN n = true := hmin_n.resolve_left (by omega)
    unfold checkMinN at hchk
    have hd_lt : Nat.dist x (aSeq (n - 1)) < Nat.dist (aSeq n) (aSeq (n - 1)) + 1 := Nat.lt_succ_of_le hle
    have hd_ok := List.all_eq_true.mp hchk (Nat.dist x (aSeq (n - 1))) (List.mem_range.mpr hd_lt)
    rw [Bool.and_eq_true] at hd_ok
    have hcontra : (Nat.dist x (aSeq (n - 1)) < Nat.dist (aSeq n) (aSeq (n - 1)) ∨ x < aSeq n) → False := by
      intro hbetter
      by_cases hxu : x ≤ aSeq (n - 1)
      · have hdu : Nat.dist x (aSeq (n - 1)) ≤ aSeq (n - 1) := by
          unfold Nat.dist; omega
        have hx_eq : aSeq (n - 1) - Nat.dist x (aSeq (n - 1)) = x := by
          unfold Nat.dist; omega
        have hlo := hd_ok.1
        rw [hx_eq] at hlo
        have hcond : (decide (Nat.dist x (aSeq (n - 1)) ≤ aSeq (n - 1)) && decide (0 < x) &&
            (decide (Nat.dist x (aSeq (n - 1)) < Nat.dist (aSeq n) (aSeq (n - 1))) || decide (x < aSeq n))) = true := by
          simp [hdu, hopt.1, hbetter]
        have hfalse : !(radOptB n x) = true := by simpa [hcond] using hlo
        rw [hoptB] at hfalse
        exact Bool.noConfusion hfalse
      · have hx_eq : aSeq (n - 1) + Nat.dist x (aSeq (n - 1)) = x := by
          unfold Nat.dist; omega
        have hhi := hd_ok.2
        rw [hx_eq] at hhi
        have hcond : (decide (0 < x) &&
            (decide (Nat.dist x (aSeq (n - 1)) < Nat.dist (aSeq n) (aSeq (n - 1))) || decide (x < aSeq n))) = true := by
          simp [hopt.1, hbetter]
        have hfalse : !(radOptB n x) = true := by simpa [hcond] using hhi
        rw [hoptB] at hfalse
        exact Bool.noConfusion hfalse
    by_cases heq : Nat.dist (aSeq n) (aSeq (n - 1)) = Nat.dist x (aSeq (n - 1))
    · refine Or.inr ⟨heq, ?_⟩
      by_contra hnotle
      exact hcontra (Or.inr (Nat.not_le.mp hnotle))
    · exact False.elim (hcontra (Or.inl (Nat.lt_of_le_of_ne hle (Ne.symm heq))))
