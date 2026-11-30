/-
Copyright (c) 2026 Zongkai Lin (Shanghai Jiao Tong University School of Medicine). All rights reserved.
Released under the MIT license as described in the file LICENSE.
Author: Zongkai Lin (林宗恺)
-/
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace ShadowBinomialPeriods

/-!
# Resolution of R. J. Mathar's Conjecture on OEIS A396574 and OEIS A144872

* **OEIS A144871(n, k)** (Alois P. Heinz, 2009): For `n ≥ 1, k ≥ 1`, the `n`-th term of the
  Halbeisen–Hungerbühler shadow transform of `j ↦ binomial(j + k - 1, k)`, i.e., the number of
  `j ∈ {0, 1, ..., n - 1}` such that `n ∣ binomial(j + k - 1, k)`.
* **OEIS A144872(n)** (Alois P. Heinz, 2008): The fundamental (least positive) period of row `n`
  (`k ↦ A144871(n, k)`, `k ≥ 1`) of `A144871`.
* **OEIS A396574(n)** (Yifan Xie, Jul 2026): The smallest positive integer `k` such that
  `n ∣ binomial(k, m)` for all `1 ≤ m ≤ n - 1`.
* **Conjecture (R. J. Mathar, Jul 21, 2026, OEIS A396574)**:
  `A396574` differs from `A144872` only at `n = 2`.
-/

/-- `A144871 n k`: Number of `j ∈ {0, ..., n - 1}` such that `n ∣ Nat.choose (j + k - 1) k`. -/
def A144871 (n k : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => n ∣ Nat.choose (j + k - 1) k)).card

/-- `IsRowPeriod n P`: `P ≥ 1` is a positive period of `k ↦ A144871 n k` for `k ≥ 1`. -/
def IsRowPeriod (n P : ℕ) : Prop :=
  1 ≤ P ∧ ∀ k, 1 ≤ k → A144871 n (k + P) = A144871 n k

/-- `A144872 n`: The fundamental (least positive) period of the `n`-th row of `A144871`. -/
noncomputable def A144872 (n : ℕ) : ℕ :=
  sInf {P : ℕ | IsRowPeriod n P}

/-- `IsBinomMultiple n k`: `k ≥ 1` and `n ∣ Nat.choose k m` for all `1 ≤ m ≤ n - 1`. -/
def IsBinomMultiple (n k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ m, 1 ≤ m → m ≤ n - 1 → n ∣ Nat.choose k m

/-- `A396574 n`: Smallest `k ≥ 1` such that `n ∣ Nat.choose k m` for all `1 ≤ m ≤ n - 1`. -/
noncomputable def A396574 (n : ℕ) : ℕ :=
  sInf {k : ℕ | IsBinomMultiple n k}

/-- Auxiliary prime-power product `n * ∏_{p ∈ n.primeFactors} p ^ Nat.log p M`. -/
def closedFormAux (n M : ℕ) : ℕ :=
  n * ∏ p ∈ n.primeFactors, p ^ Nat.log p M

/-- Closed-form expression `n * ∏_{p ∈ n.primeFactors} p ^ Nat.log p (n - 1)`. -/
def closedForm (n : ℕ) : ℕ :=
  closedFormAux n (n - 1)

/-! ## Section 1: Prime-power factorization and divisibility for `closedFormAux` -/

lemma coprime_prod_right {A : ℕ} {s : Finset ℕ} {g : ℕ → ℕ}
    (hall : ∀ q ∈ s, Nat.Coprime A (g q)) : Nat.Coprime A (∏ q ∈ s, g q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq_not_mem ih =>
    rw [Finset.prod_insert hq_not_mem]
    exact (hall q (Finset.mem_insert_self q s)).mul_right
      (ih (fun r hr => hall r (Finset.mem_insert_of_mem hr)))

lemma prod_prime_pow_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (f : ℕ → ℕ) {K : ℕ}
    (hdvd : ∀ p ∈ s, p ^ f p ∣ K) : (∏ p ∈ s, p ^ f p) ∣ K := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not_mem ih =>
    rw [Finset.prod_insert hp_not_mem]
    have hp : Nat.Prime p := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ f p) (∏ q ∈ s, q ^ f q) := by
      apply coprime_prod_right
      intro q hq
      have hq_prime : Nat.Prime q := hs' q hq
      have hne : p ≠ q := fun h => hp_not_mem (h ▸ hq)
      exact ((Nat.coprime_primes hp hq_prime).mpr hne).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd p (Finset.mem_insert_self p s))
      (ih hs' (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

lemma nat_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
  have h := Nat.prod_factorization_pow_eq_self hn
  simpa [Finsupp.prod] using h.symm

lemma nat_dvd_iff_primeFactors {n X : ℕ} (hn : n ≠ 0) :
    n ∣ X ↔ ∀ p ∈ n.primeFactors, p ^ (n.factorization p) ∣ X := by
  constructor
  · intro h p hp
    rw [nat_eq_prod_primeFactors hn] at h
    exact dvd_trans (Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q)) hp) h
  · intro h
    rw [nat_eq_prod_primeFactors hn]
    exact prod_prime_pow_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp) _ h

lemma closedFormAux_eq_prod {n M : ℕ} (hn : n ≠ 0) :
    closedFormAux n M = ∏ p ∈ n.primeFactors, p ^ (n.factorization p + Nat.log p M) := by
  unfold closedFormAux
  conv_lhs =>
    arg 1
    rw [nat_eq_prod_primeFactors hn]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro p _
  rw [pow_add]

lemma closedFormAux_pos {n M : ℕ} (hn : 1 ≤ n) : 1 ≤ closedFormAux n M := by
  rw [closedFormAux_eq_prod (by omega)]
  exact Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma closedForm_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ closedForm n :=
  closedFormAux_pos hn

lemma dvd_closedForm (n : ℕ) : n ∣ closedForm n :=
  ⟨∏ p ∈ n.primeFactors, p ^ Nat.log p (n - 1), rfl⟩

lemma le_closedForm {n : ℕ} (hn : 1 ≤ n) : n ≤ closedForm n :=
  Nat.le_of_dvd (closedForm_pos hn) (dvd_closedForm n)

lemma closedFormAux_dvd_iff {n M K : ℕ} (hn : n ≠ 0) :
    closedFormAux n M ∣ K ↔
      ∀ p ∈ n.primeFactors, p ^ (n.factorization p + Nat.log p M) ∣ K := by
  rw [closedFormAux_eq_prod hn]
  constructor
  · intro h p hp
    exact dvd_trans
      (Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q + Nat.log q M)) hp) h
  · intro h
    exact prod_prime_pow_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp) _ h

lemma log_pred_two_eq_log_pred_one {n p : ℕ} (hn : 3 ≤ n) (hp_mem : p ∈ n.primeFactors) :
    Nat.log p (n - 2) = Nat.log p (n - 1) := by
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hle : Nat.log p (n - 2) ≤ Nat.log p (n - 1) := Nat.log_mono_right (by omega)
  by_contra hne
  have hlt : Nat.log p (n - 2) + 1 ≤ Nat.log p (n - 1) := by omega
  set d := Nat.log p (n - 1)
  have hd_le : p ^ d ≤ n - 1 := Nat.pow_log_le_self p (by omega)
  have hlt_pow : n - 2 < p ^ (Nat.log p (n - 2) + 1) :=
    Nat.lt_pow_succ_log_self hp.one_lt (n - 2)
  have hpow_mono : p ^ (Nat.log p (n - 2) + 1) ≤ p ^ d :=
    Nat.pow_le_pow_right hp.pos hlt
  have heq : p ^ d = n - 1 := by omega
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, pow_zero] at heq
    omega
  have hp_dvd_n1 : p ∣ n - 1 := by
    rw [← heq]
    exact dvd_pow_self p hd_ne
  have hn_eq : (n - 1) + 1 = n := by omega
  rw [← hn_eq] at hdvd
  have hp_dvd_one : p ∣ 1 := (Nat.dvd_add_right hp_dvd_n1).mp hdvd
  exact hp.not_dvd_one hp_dvd_one

lemma closedFormAux_pred_two_eq {n : ℕ} (hn : 3 ≤ n) :
    closedFormAux n (n - 2) = closedForm n := by
  unfold closedForm closedFormAux
  congr 1
  refine Finset.prod_congr rfl ?_
  intro p hp
  rw [log_pred_two_eq_log_pred_one hn hp]

/-! ## Section 2: Unified p-adic valuation identities for descending and ascending binomials -/

def subProd (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => subProd K m * (K - (m + 1))

def addProd (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => addProd K m * (K + (m + 1))

lemma choose_mul_fact_eq_subProd (K : ℕ) :
    ∀ m : ℕ, K.choose (m + 1) * ((m + 1) * m.factorial) = K * subProd K m
  | 0 => by simp [subProd]
  | m + 1 => by
    have hstep := Nat.choose_succ_right_eq K (m + 1)
    have ih := choose_mul_fact_eq_subProd K m
    calc
      K.choose (m + 2) * ((m + 2) * (m + 1).factorial)
          = (K.choose (m + 2) * (m + 2)) * ((m + 1) * m.factorial) := by
            rw [Nat.factorial_succ]; ring
      _ = (K.choose (m + 1) * (K - (m + 1))) * ((m + 1) * m.factorial) := by
            rw [hstep]
      _ = (K.choose (m + 1) * ((m + 1) * m.factorial)) * (K - (m + 1)) := by ring
      _ = (K * subProd K m) * (K - (m + 1)) := by rw [ih]
      _ = K * subProd K (m + 1) := by simp [subProd, mul_assoc]

lemma add_choose_mul_fact_eq_addProd (k : ℕ) :
    ∀ m : ℕ, (k + (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) =
      (k + 1) * addProd (k + 1) m
  | 0 => by simp [addProd]
  | m + 1 => by
    have hstep := Nat.add_one_mul_choose_eq (k + m + 1) (m + 1)
    have hrewrite : k + (m + 1 + 1) = k + m + 1 + 1 := by omega
    have ih := add_choose_mul_fact_eq_addProd k m
    calc
      (k + (m + 2)).choose (m + 2) * ((m + 2) * (m + 1).factorial)
          = ((k + m + 1 + 1).choose (m + 1 + 1) * (m + 1 + 1)) * ((m + 1) * m.factorial) := by
            rw [Nat.factorial_succ, hrewrite]; ring
      _ = ((k + m + 1 + 1) * (k + m + 1).choose (m + 1)) * ((m + 1) * m.factorial) := by
            rw [← hstep]
      _ = ((k + (m + 1)).choose (m + 1) * ((m + 1) * m.factorial)) * ((k + 1) + (m + 1)) := by
            have h1 : k + m + 1 = k + (m + 1) := by omega
            rw [h1]; ring
      _ = ((k + 1) * addProd (k + 1) m) * ((k + 1) + (m + 1)) := by rw [ih]
      _ = (k + 1) * addProd (k + 1) (m + 1) := by simp [addProd, mul_assoc]

lemma padicValNat_sub_eq_of_dvd {p c K i : ℕ} [Fact p.Prime]
    (hK : 1 ≤ K) (hdvd : p ^ c ∣ K) (hi_pos : 1 ≤ i) (hi_lt : i < p ^ c) :
    i < K ∧ padicValNat p (K - i) = padicValNat p i := by
  have hpc_le_K : p ^ c ≤ K := Nat.le_of_dvd (by omega) hdvd
  have hiK : i < K := lt_of_lt_of_le hi_lt hpc_le_K
  refine ⟨hiK, ?_⟩
  set v := padicValNat p i
  have hv_dvd_i : p ^ v ∣ i := (padicValNat_dvd_iff v i).mpr (Or.inr le_rfl)
  have hv1_ndvd_i : ¬ (p ^ (v + 1) ∣ i) := by
    rw [padicValNat_dvd_iff]; omega
  have hv_lt_c : v < c := by
    by_contra hge
    have hi_dvd : p ^ c ∣ i := dvd_trans (pow_dvd_pow p (by omega)) hv_dvd_i
    have hle : p ^ c ≤ i := Nat.le_of_dvd (by omega) hi_dvd
    omega
  have hv1_dvd_K : p ^ (v + 1) ∣ K := dvd_trans (pow_dvd_pow p (by omega)) hdvd
  have hv_dvd_K : p ^ v ∣ K := dvd_trans (pow_dvd_pow p (Nat.le_succ v)) hv1_dvd_K
  have hv_dvd_sub : p ^ v ∣ K - i := Nat.dvd_sub hv_dvd_K hv_dvd_i
  have hv1_ndvd_sub : ¬ (p ^ (v + 1) ∣ K - i) := by
    intro hsub
    have h_eq : (K - i) + i = K := by omega
    rw [← h_eq] at hv1_dvd_K
    exact hv1_ndvd_i ((Nat.dvd_add_right hsub).mp hv1_dvd_K)
  have hle1 : v ≤ padicValNat p (K - i) := by
    rcases (padicValNat_dvd_iff v (K - i)).mp hv_dvd_sub with h0 | hle
    · omega
    · exact hle
  have hlt2 : ¬ (v + 1 ≤ padicValNat p (K - i)) := by
    intro hle2
    exact hv1_ndvd_sub ((padicValNat_dvd_iff (v + 1) (K - i)).mpr (Or.inr hle2))
  omega

lemma padicValNat_add_eq_of_dvd {p c K i : ℕ} [Fact p.Prime]
    (hdvd : p ^ c ∣ K) (hi_pos : 1 ≤ i) (hi_lt : i < p ^ c) :
    padicValNat p (K + i) = padicValNat p i := by
  set v := padicValNat p i
  have hv_dvd_i : p ^ v ∣ i := (padicValNat_dvd_iff v i).mpr (Or.inr le_rfl)
  have hv1_ndvd_i : ¬ (p ^ (v + 1) ∣ i) := by
    rw [padicValNat_dvd_iff]; omega
  have hv_lt_c : v < c := by
    by_contra hge
    have hi_dvd : p ^ c ∣ i := dvd_trans (pow_dvd_pow p (by omega)) hv_dvd_i
    have hle : p ^ c ≤ i := Nat.le_of_dvd (by omega) hi_dvd
    omega
  have hv1_dvd_K : p ^ (v + 1) ∣ K := dvd_trans (pow_dvd_pow p (by omega)) hdvd
  have hv_dvd_K : p ^ v ∣ K := dvd_trans (pow_dvd_pow p (Nat.le_succ v)) hv1_dvd_K
  have hv_dvd_add : p ^ v ∣ K + i := Nat.dvd_add hv_dvd_K hv_dvd_i
  have hv1_ndvd_add : ¬ (p ^ (v + 1) ∣ K + i) := by
    intro hadd
    exact hv1_ndvd_i ((Nat.dvd_add_right hv1_dvd_K).mp hadd)
  have hle1 : v ≤ padicValNat p (K + i) := by
    rcases (padicValNat_dvd_iff v (K + i)).mp hv_dvd_add with h0 | hle
    · omega
    · exact hle
  have hlt2 : ¬ (v + 1 ≤ padicValNat p (K + i)) := by
    intro hle2
    exact hv1_ndvd_add ((padicValNat_dvd_iff (v + 1) (K + i)).mpr (Or.inr hle2))
  omega

lemma subProd_ne_zero_and_val {p c K : ℕ} [Fact p.Prime] (hK : 1 ≤ K) (hdvd : p ^ c ∣ K) :
    ∀ m : ℕ, m < p ^ c → subProd K m ≠ 0 ∧ padicValNat p (subProd K m) = padicValNat p m.factorial
  | 0, _ => by simp [subProd]
  | m + 1, hm => by
    obtain ⟨ih_ne, ih_val⟩ := subProd_ne_zero_and_val hK hdvd m (by omega)
    obtain ⟨hiK, hval_i⟩ := padicValNat_sub_eq_of_dvd hK hdvd (by omega) hm
    have hsub_ne : K - (m + 1) ≠ 0 := by omega
    refine ⟨mul_ne_zero ih_ne hsub_ne, ?_⟩
    simp only [subProd]
    rw [padicValNat.mul ih_ne hsub_ne, ih_val, hval_i, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero m), add_comm]

lemma addProd_ne_zero_and_val {p c K : ℕ} [Fact p.Prime] (hdvd : p ^ c ∣ K) :
    ∀ m : ℕ, m < p ^ c → addProd K m ≠ 0 ∧ padicValNat p (addProd K m) = padicValNat p m.factorial
  | 0, _ => by simp [addProd]
  | m + 1, hm => by
    obtain ⟨ih_ne, ih_val⟩ := addProd_ne_zero_and_val hdvd m (by omega)
    have hval_i := padicValNat_add_eq_of_dvd hdvd (by omega) hm
    have hadd_ne : K + (m + 1) ≠ 0 := by omega
    refine ⟨mul_ne_zero ih_ne hadd_ne, ?_⟩
    simp only [addProd]
    rw [padicValNat.mul ih_ne hadd_ne, ih_val, hval_i, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero m), add_comm]

lemma padicValNat_choose_of_dvd {p c K r : ℕ} [Fact p.Prime]
    (hK : 1 ≤ K) (hdvd : p ^ c ∣ K) (hr1 : 1 ≤ r) (hr_le : r ≤ p ^ c) :
    K.choose r ≠ 0 ∧ padicValNat p (K.choose r) + padicValNat p r = padicValNat p K := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hm_lt : m < p ^ c := by omega
  have hpc_le_K : p ^ c ≤ K := Nat.le_of_dvd (by omega) hdvd
  have hchoose_pos : 0 < K.choose (m + 1) := Nat.choose_pos (by omega)
  have hchoose_ne : K.choose (m + 1) ≠ 0 := by omega
  obtain ⟨hsub_ne, hsub_val⟩ := subProd_ne_zero_and_val hK hdvd m hm_lt
  have hid := choose_mul_fact_eq_subProd K m
  have hfact_ne : (m + 1) * m.factorial ≠ 0 := mul_ne_zero (by omega) (Nat.factorial_ne_zero m)
  have hv := congrArg (padicValNat p) hid
  rw [padicValNat.mul hchoose_ne hfact_ne, padicValNat.mul (by omega) (Nat.factorial_ne_zero m),
      padicValNat.mul (by omega) hsub_ne, hsub_val] at hv
  exact ⟨hchoose_ne, by omega⟩

lemma padicValNat_add_choose_of_dvd {p c k r : ℕ} [Fact p.Prime]
    (hdvd : p ^ c ∣ k + 1) (hr1 : 1 ≤ r) (hr_le : r ≤ p ^ c) :
    (k + r).choose r ≠ 0 ∧
      padicValNat p ((k + r).choose r) + padicValNat p r = padicValNat p (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hm_lt : m < p ^ c := by omega
  have hchoose_pos : 0 < (k + (m + 1)).choose (m + 1) := Nat.choose_pos (by omega)
  have hchoose_ne : (k + (m + 1)).choose (m + 1) ≠ 0 := by omega
  obtain ⟨hadd_ne, hadd_val⟩ := addProd_ne_zero_and_val hdvd m hm_lt
  have hid := add_choose_mul_fact_eq_addProd k m
  have hfact_ne : (m + 1) * m.factorial ≠ 0 := mul_ne_zero (by omega) (Nat.factorial_ne_zero m)
  have hv := congrArg (padicValNat p) hid
  rw [padicValNat.mul hchoose_ne hfact_ne, padicValNat.mul (by omega) (Nat.factorial_ne_zero m),
      padicValNat.mul (by omega) hadd_ne, hadd_val] at hv
  exact ⟨hchoose_ne, by omega⟩

/-! ## Section 3: Exact characterizations via `closedFormAux` and formula for `A396574` -/

theorem forall_dvd_choose_iff_closedFormAux_dvd {n M K : ℕ}
    (hn : 1 ≤ n) (hM : n = 1 ∨ 1 ≤ M) (hK : 1 ≤ K) :
    (∀ m, 1 ≤ m → m ≤ M → n ∣ K.choose m) ↔ closedFormAux n M ∣ K := by
  rw [closedFormAux_dvd_iff (by omega)]
  constructor
  · intro hall p hp_mem
    rcases hM with rfl | hM_pos
    · simp at hp_mem
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have : Fact p.Prime := ⟨hp⟩
      set a := n.factorization p
      have ha_pos : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp (by omega)
        (Nat.dvd_of_mem_primeFactors hp_mem)
      set d := Nat.log p M
      have h_ind : ∀ c ≤ d, p ^ (a + c) ∣ K := by
        intro c
        induction c with
        | zero =>
          intro _
          rw [add_zero]
          have h1 : n ∣ K.choose 1 := hall 1 le_rfl hM_pos
          rw [Nat.choose_one_right] at h1
          exact ((nat_dvd_iff_primeFactors (by omega)).mp h1) p hp_mem
        | succ c ih =>
          intro hc
          have hprev : p ^ (a + c) ∣ K := ih (by omega)
          have hpc1_dvd : p ^ (c + 1) ∣ K :=
            dvd_trans (pow_dvd_pow p (by omega)) hprev
          have hpc1_le_M : p ^ (c + 1) ≤ M :=
            le_trans (Nat.pow_le_pow_right hp.pos hc) (Nat.pow_log_le_self p (by omega))
          have hp_pos : 1 ≤ p ^ (c + 1) := Nat.one_le_pow _ _ hp.pos
          obtain ⟨hch_ne, hval_eq⟩ := padicValNat_choose_of_dvd hK hpc1_dvd hp_pos le_rfl
          have hn_dvd : n ∣ K.choose (p ^ (c + 1)) := hall (p ^ (c + 1)) hp_pos hpc1_le_M
          have hpa_dvd : p ^ a ∣ K.choose (p ^ (c + 1)) :=
            ((nat_dvd_iff_primeFactors (by omega)).mp hn_dvd) p hp_mem
          have ha_le : a ≤ padicValNat p (K.choose (p ^ (c + 1))) := by
            rcases (padicValNat_dvd_iff a _).mp hpa_dvd with h0 | hle
            · exact absurd h0 hch_ne
            · exact hle
          rw [padicValNat.prime_pow] at hval_eq
          exact (padicValNat_dvd_iff (a + (c + 1)) K).mpr (Or.inr (by omega))
      exact h_ind d le_rfl
  · intro hdvd_all m hm1 hmM
    rw [nat_dvd_iff_primeFactors (by omega)]
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    set a := n.factorization p
    have ha_pos : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp (by omega)
      (Nat.dvd_of_mem_primeFactors hp_mem)
    set d := Nat.log p M
    have hpad_dvd : p ^ (a + d) ∣ K := hdvd_all p hp_mem
    have hpd1_dvd : p ^ (d + 1) ∣ K := dvd_trans (pow_dvd_pow p (by omega)) hpad_dvd
    have hm_lt : m < p ^ (d + 1) :=
      lt_of_le_of_lt hmM (Nat.lt_pow_succ_log_self hp.one_lt M)
    obtain ⟨_, hval_eq⟩ := padicValNat_choose_of_dvd hK hpd1_dvd hm1 (by omega)
    have hval_m_le : padicValNat p m ≤ d := by
      by_contra hgt
      have hd1_dvd : p ^ (d + 1) ∣ m :=
        (padicValNat_dvd_iff (d + 1) m).mpr (Or.inr (by omega))
      have hle : p ^ (d + 1) ≤ m := Nat.le_of_dvd (by omega) hd1_dvd
      omega
    have hval_K_ge : a + d ≤ padicValNat p K := by
      rcases (padicValNat_dvd_iff (a + d) K).mp hpad_dvd with h0 | hle
      · omega
      · exact hle
    exact (padicValNat_dvd_iff a _).mpr (Or.inr (by omega))

theorem forall_dvd_add_choose_iff_closedFormAux_dvd {n M k : ℕ}
    (hn : 1 ≤ n) (hM : n = 1 ∨ 1 ≤ M) :
    (∀ r, 1 ≤ r → r ≤ M → n ∣ (k + r).choose r) ↔ closedFormAux n M ∣ (k + 1) := by
  rw [closedFormAux_dvd_iff (by omega)]
  constructor
  · intro hall p hp_mem
    rcases hM with rfl | hM_pos
    · simp at hp_mem
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have : Fact p.Prime := ⟨hp⟩
      set a := n.factorization p
      have ha_pos : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp (by omega)
        (Nat.dvd_of_mem_primeFactors hp_mem)
      set d := Nat.log p M
      have h_ind : ∀ c ≤ d, p ^ (a + c) ∣ (k + 1) := by
        intro c
        induction c with
        | zero =>
          intro _
          rw [add_zero]
          have h1 : n ∣ (k + 1).choose 1 := hall 1 le_rfl hM_pos
          rw [Nat.choose_one_right] at h1
          exact ((nat_dvd_iff_primeFactors (by omega)).mp h1) p hp_mem
        | succ c ih =>
          intro hc
          have hprev : p ^ (a + c) ∣ (k + 1) := ih (by omega)
          have hpc1_dvd : p ^ (c + 1) ∣ (k + 1) :=
            dvd_trans (pow_dvd_pow p (by omega)) hprev
          have hpc1_le_M : p ^ (c + 1) ≤ M :=
            le_trans (Nat.pow_le_pow_right hp.pos hc) (Nat.pow_log_le_self p (by omega))
          have hp_pos : 1 ≤ p ^ (c + 1) := Nat.one_le_pow _ _ hp.pos
          obtain ⟨hch_ne, hval_eq⟩ := padicValNat_add_choose_of_dvd hpc1_dvd hp_pos le_rfl
          have hn_dvd : n ∣ (k + p ^ (c + 1)).choose (p ^ (c + 1)) :=
            hall (p ^ (c + 1)) hp_pos hpc1_le_M
          have hpa_dvd : p ^ a ∣ (k + p ^ (c + 1)).choose (p ^ (c + 1)) :=
            ((nat_dvd_iff_primeFactors (by omega)).mp hn_dvd) p hp_mem
          have ha_le : a ≤ padicValNat p ((k + p ^ (c + 1)).choose (p ^ (c + 1))) := by
            rcases (padicValNat_dvd_iff a _).mp hpa_dvd with h0 | hle
            · exact absurd h0 hch_ne
            · exact hle
          rw [padicValNat.prime_pow] at hval_eq
          exact (padicValNat_dvd_iff (a + (c + 1)) (k + 1)).mpr (Or.inr (by omega))
      exact h_ind d le_rfl
  · intro hdvd_all r hr1 hrM
    rw [nat_dvd_iff_primeFactors (by omega)]
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    set a := n.factorization p
    have ha_pos : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp (by omega)
      (Nat.dvd_of_mem_primeFactors hp_mem)
    set d := Nat.log p M
    have hpad_dvd : p ^ (a + d) ∣ (k + 1) := hdvd_all p hp_mem
    have hpd1_dvd : p ^ (d + 1) ∣ (k + 1) := dvd_trans (pow_dvd_pow p (by omega)) hpad_dvd
    have hr_lt : r < p ^ (d + 1) :=
      lt_of_le_of_lt hrM (Nat.lt_pow_succ_log_self hp.one_lt M)
    obtain ⟨_, hval_eq⟩ := padicValNat_add_choose_of_dvd hpd1_dvd hr1 (by omega)
    have hval_r_le : padicValNat p r ≤ d := by
      by_contra hgt
      have hd1_dvd : p ^ (d + 1) ∣ r :=
        (padicValNat_dvd_iff (d + 1) r).mpr (Or.inr (by omega))
      have hle : p ^ (d + 1) ≤ r := Nat.le_of_dvd (by omega) hd1_dvd
      omega
    have hval_K_ge : a + d ≤ padicValNat p (k + 1) := by
      rcases (padicValNat_dvd_iff (a + d) (k + 1)).mp hpad_dvd with h0 | hle
      · omega
      · exact hle
    exact (padicValNat_dvd_iff a _).mpr (Or.inr (by omega))

lemma isBinomMultiple_iff {n k : ℕ} (hn : 1 ≤ n) :
    IsBinomMultiple n k ↔ 1 ≤ k ∧ closedForm n ∣ k := by
  unfold IsBinomMultiple closedForm
  constructor
  · rintro ⟨hk, hall⟩
    exact ⟨hk, (forall_dvd_choose_iff_closedFormAux_dvd hn (by omega) hk).mp hall⟩
  · rintro ⟨hk, hdvd⟩
    exact ⟨hk, (forall_dvd_choose_iff_closedFormAux_dvd hn (by omega) hk).mpr hdvd⟩

lemma closedForm_isBinomMultiple {n : ℕ} (hn : 1 ≤ n) :
    IsBinomMultiple n (closedForm n) :=
  (isBinomMultiple_iff hn).mpr ⟨closedForm_pos hn, dvd_rfl⟩

/-- Exact closed-form formula for `OEIS A396574`:
`A396574(n) = n * ∏_{p ∣ n} p ^ ⌊log_p(n - 1)⌋` for all `n ≥ 1`. -/
theorem A396574_eq_closedForm {n : ℕ} (hn : 1 ≤ n) :
    A396574 n = closedForm n := by
  unfold A396574
  apply le_antisymm
  · exact Nat.sInf_le (closedForm_isBinomMultiple hn)
  · have hne : ({k : ℕ | IsBinomMultiple n k}).Nonempty :=
      ⟨closedForm n, closedForm_isBinomMultiple hn⟩
    have hmem : IsBinomMultiple n (sInf {k : ℕ | IsBinomMultiple n k}) := Nat.sInf_mem hne
    obtain ⟨hk_pos, hdvd⟩ := (isBinomMultiple_iff hn).mp hmem
    exact Nat.le_of_dvd hk_pos hdvd

/-! ## Section 4: Fundamental row periods `A144872` of `A144871` -/

lemma A144871_one (k : ℕ) : A144871 1 k = 1 := by
  unfold A144871
  have h : (Finset.range 1).filter (fun j => 1 ∣ Nat.choose (j + k - 1) k) = {0} := by
    ext j
    simp
  rw [h]
  simp

lemma A144872_one : A144872 1 = 1 := by
  unfold A144872
  have h1 : IsRowPeriod 1 1 := ⟨le_rfl, fun k _ => by simp [A144871_one]⟩
  apply le_antisymm
  · exact Nat.sInf_le h1
  · have hne : ({P : ℕ | IsRowPeriod 1 P}).Nonempty := ⟨1, h1⟩
    have hmem : IsRowPeriod 1 (sInf {P : ℕ | IsRowPeriod 1 P}) := Nat.sInf_mem hne
    exact hmem.1

lemma A144871_two {k : ℕ} (hk : 1 ≤ k) : A144871 2 k = 1 := by
  unfold A144871
  have h : (Finset.range 2).filter (fun j => 2 ∣ Nat.choose (j + k - 1) k) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hdvd⟩
      interval_cases j
      · rfl
      · have h_eq : 1 + k - 1 = k := by omega
        rw [h_eq, Nat.choose_self] at hdvd
        omega
    · rintro rfl
      refine ⟨by omega, ?_⟩
      have h_eq : 0 + k - 1 = k - 1 := by omega
      rw [h_eq, Nat.choose_eq_zero_of_lt (by omega)]
      exact dvd_zero 2
  rw [h]
  simp

theorem A144872_two : A144872 2 = 1 := by
  unfold A144872
  have h1 : IsRowPeriod 2 1 := ⟨le_rfl, fun k hk => by
    rw [A144871_two (by omega), A144871_two hk]⟩
  apply le_antisymm
  · exact Nat.sInf_le h1
  · have hne : ({P : ℕ | IsRowPeriod 2 P}).Nonempty := ⟨1, h1⟩
    have hmem : IsRowPeriod 2 (sInf {P : ℕ | IsRowPeriod 2 P}) := Nat.sInf_mem hne
    exact hmem.1

lemma choose_shift_symm {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (j + k - 1).choose k = (k + (j - 1)).choose (j - 1) := by
  have heq1 : j + k - 1 = k + (j - 1) := by omega
  have heq2 : k + (j - 1) - k = j - 1 := by omega
  rw [heq1, ← Nat.choose_symm (by omega : k ≤ k + (j - 1)), heq2]

lemma closedForm_isRowPeriod {n : ℕ} (hn : 3 ≤ n) :
    IsRowPeriod n (closedForm n) := by
  set L := closedForm n
  have hL_pos : 1 ≤ L := closedForm_pos (by omega)
  refine ⟨hL_pos, ?_⟩
  intro k hk
  unfold A144871
  congr 1
  apply Finset.filter_congr
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases hj0 : j = 0
  · subst hj0
    have h1 : (0 + (k + L) - 1).choose (k + L) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (0 + k - 1).choose k = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2]
  · have hj1 : 1 ≤ j := by omega
    rw [choose_shift_symm hj1 (by omega), choose_shift_symm hj1 hk]
    set r := j - 1
    have hr_le : r ≤ n - 2 := by omega
    have hL_binom : ∀ m, 1 ≤ m → m ≤ n - 2 → n ∣ L.choose m := by
      have h_aux : closedFormAux n (n - 2) ∣ L := by
        rw [closedFormAux_pred_two_eq hn]
      exact (forall_dvd_choose_iff_closedFormAux_dvd (by omega) (by omega) hL_pos).mpr h_aux
    have hsum_eq : (k + L + r).choose r =
        (k + r).choose r +
          ∑ ij ∈ (Finset.antidiagonal r).erase (0, r), L.choose ij.1 * (k + r).choose ij.2 := by
      have hcomm : k + L + r = L + (k + r) := by omega
      rw [hcomm, Nat.add_choose_eq L (k + r) r]
      have hmem0 : (0, r) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem0]
      simp
    have hdvd_rest :
        n ∣ ∑ ij ∈ (Finset.antidiagonal r).erase (0, r), L.choose ij.1 * (k + r).choose ij.2 := by
      apply Finset.dvd_sum
      intro ij hij
      have hne : ij ≠ (0, r) := (Finset.mem_erase.mp hij).1
      have hanti : ij.1 + ij.2 = r := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hij).2
      have hij1_pos : 1 ≤ ij.1 := by
        by_contra h0
        have hij1_eq : ij.1 = 0 := by omega
        have hij2_eq : ij.2 = r := by omega
        exact hne (Prod.ext hij1_eq hij2_eq)
      have hij1_le : ij.1 ≤ n - 2 := by omega
      exact dvd_mul_of_dvd_left (hL_binom ij.1 hij1_pos hij1_le) _
    rw [hsum_eq]
    exact Nat.dvd_add_left hdvd_rest

lemma A144871_eq_pred_iff {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    A144871 n k = n - 1 ↔ closedForm n ∣ (k + 1) := by
  have hiff_all :
      A144871 n k = n - 1 ↔ ∀ r, 1 ≤ r → r ≤ n - 2 → n ∣ (k + r).choose r := by
    unfold A144871
    set F := (Finset.range n).filter (fun j => n ∣ (j + k - 1).choose k)
    set E := (Finset.range n).erase 1
    have h1_mem_range : 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hE_card : E.card = n - 1 := by
      simp [E, Finset.card_erase_of_mem h1_mem_range]
    have h1_not_F : 1 ∉ F := by
      intro hmem
      have hdvd : n ∣ (1 + k - 1).choose k := (Finset.mem_filter.mp hmem).2
      have heq : 1 + k - 1 = k := by omega
      rw [heq, Nat.choose_self] at hdvd
      have hle : n ≤ 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    have hF_sub_E : F ⊆ E := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => h1_not_F (h ▸ hj), (Finset.mem_filter.mp hj).1⟩
    constructor
    · intro hcard r hr1 hr2
      have hFE : F = E := Finset.eq_of_subset_of_card_le hF_sub_E (by omega)
      have hr1_mem_E : r + 1 ∈ E :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      have hr1_mem_F : r + 1 ∈ F := hFE ▸ hr1_mem_E
      have hdvd : n ∣ (r + 1 + k - 1).choose k := (Finset.mem_filter.mp hr1_mem_F).2
      rw [choose_shift_symm (by omega) hk] at hdvd
      simpa using hdvd
    · intro hall
      have hE_sub_F : E ⊆ F := by
        intro j hj
        have hj_ne1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
        have hj_lt : j < n := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          have heq : 0 + k - 1 = k - 1 := by omega
          rw [heq, Nat.choose_eq_zero_of_lt (by omega)]
          exact dvd_zero n
        · rw [choose_shift_symm (by omega) hk]
          exact hall (j - 1) (by omega) (by omega)
      have hFE : F = E := Finset.Subset.antisymm hF_sub_E hE_sub_F
      rw [hFE, hE_card]
  rw [hiff_all, forall_dvd_add_choose_iff_closedFormAux_dvd (by omega) (by omega),
      closedFormAux_pred_two_eq hn]

theorem A144872_eq_closedForm_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    A144872 n = closedForm n := by
  unfold A144872
  set L := closedForm n
  have hL_per : IsRowPeriod n L := closedForm_isRowPeriod hn
  apply le_antisymm
  · exact Nat.sInf_le hL_per
  · set P := sInf {P : ℕ | IsRowPeriod n P}
    have hne : ({P : ℕ | IsRowPeriod n P}).Nonempty := ⟨L, hL_per⟩
    have hP_per : IsRowPeriod n P := Nat.sInf_mem hne
    have hL_ge3 : 3 ≤ L := le_trans hn (le_closedForm (by omega))
    set k₀ := L - 1
    have hk₀_pos : 1 ≤ k₀ := by omega
    have hk₀_max : A144871 n k₀ = n - 1 := by
      rw [A144871_eq_pred_iff hn hk₀_pos]
      have heq : k₀ + 1 = L := by omega
      rw [heq]
    have hk₀P_max : A144871 n (k₀ + P) = n - 1 := by
      rw [hP_per.2 k₀ hk₀_pos, hk₀_max]
    have hL_dvd_sum : L ∣ (k₀ + P + 1) :=
      (A144871_eq_pred_iff hn (by omega)).mp hk₀P_max
    have hsum_eq : k₀ + P + 1 = L + P := by omega
    rw [hsum_eq] at hL_dvd_sum
    have hL_dvd_P : L ∣ P := (Nat.dvd_add_right dvd_rfl).mp hL_dvd_sum
    exact Nat.le_of_dvd hP_per.1 hL_dvd_P

/-! ## Section 5: Main Theorems — Resolution of R. J. Mathar's Conjecture (Jul 2026) -/

/-- Complete closed-form formula for `OEIS A144872(n)` for every `n ≥ 1`. -/
theorem A144872_formula {n : ℕ} (hn : 1 ≤ n) :
    A144872 n = if n = 2 then 1 else closedForm n := by
  by_cases hn2 : n = 2
  · subst hn2
    simp [A144872_two]
  · rw [if_neg hn2]
    rcases (by omega : n = 1 ∨ 3 ≤ n) with rfl | hn3
    · rw [A144872_one]
      simp [closedForm, closedFormAux]
    · exact A144872_eq_closedForm_of_ge_three hn3

/-- Exact relation between `OEIS A144872` and `OEIS A396574` for all `n ≥ 1`. -/
theorem A144872_eq_ite_A396574 {n : ℕ} (hn : 1 ≤ n) :
    A144872 n = if n = 2 then 1 else A396574 n := by
  rw [A144872_formula hn, A396574_eq_closedForm hn]

/-- **Resolution of R. J. Mathar's Conjecture (OEIS A396574, Jul 21, 2026)**:
For all `n ≥ 1`, `A396574(n)` agrees with `A144872(n)` if and only if `n ≠ 2`
(with `A144872(2) = 1` and `A396574(2) = 2`). -/
theorem mathar_conjecture_A396574_A144872 {n : ℕ} (hn : 1 ≤ n) :
    (A396574 n = A144872 n ↔ n ≠ 2) ∧ (A144872 2 = 1 ∧ A396574 2 = 2) := by
  have hA396_2 : A396574 2 = 2 := by
    rw [A396574_eq_closedForm (by omega)]
    have hp2 : (2 : ℕ).primeFactors = {2} := by
      ext p
      simp [Nat.prime_two]
    simp [closedForm, closedFormAux, hp2]
  refine ⟨?_, ⟨A144872_two, hA396_2⟩⟩
  constructor
  · intro heq h2
    subst h2
    rw [A144872_two, hA396_2] at heq
    omega
  · intro hne
    rw [A144872_eq_ite_A396574 hn, if_neg hne]

/-! ## Section 6: Faithful OEIS Data Sanity Checks (Kernel-Checked, Zero `native_decide`) -/

/-- Decidable check predicate matching `IsBinomMultiple n k`. -/
def checkBinomMultiple (n k : ℕ) : Bool :=
  (1 ≤ k) && ((List.range (n - 1)).all fun idx => n ∣ k.choose (idx + 1))

lemma checkBinomMultiple_eq_true_iff {n k : ℕ} :
    checkBinomMultiple n k = true ↔ IsBinomMultiple n k := by
  unfold checkBinomMultiple IsBinomMultiple
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hk, hall⟩
    refine ⟨hk, fun m hm1 hm2 => ?_⟩
    have hidx : m - 1 < n - 1 := by omega
    have h := hall (m - 1) hidx
    rwa [show m - 1 + 1 = m by omega] at h
  · rintro ⟨hk, hall⟩
    exact ⟨hk, fun idx hidx => hall (idx + 1) (by omega) (by omega)⟩

lemma A396574_eq_of_minimal {n V : ℕ}
    (hV : checkBinomMultiple n V = true)
    (hmin : ((List.range (V - 1)).all fun idx => !checkBinomMultiple n (idx + 1)) = true) :
    A396574 n = V := by
  have hV' : IsBinomMultiple n V := checkBinomMultiple_eq_true_iff.mp hV
  unfold A396574
  apply le_antisymm (Nat.sInf_le hV')
  have hne : ({k : ℕ | IsBinomMultiple n k}).Nonempty := ⟨V, hV'⟩
  have hmem : IsBinomMultiple n (sInf {k : ℕ | IsBinomMultiple n k}) := Nat.sInf_mem hne
  by_contra hlt
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hmin
  set k := sInf {k : ℕ | IsBinomMultiple n k}
  have hk_pos : 1 ≤ k := hmem.1
  have hidx : k - 1 < V - 1 := by omega
  have hfalse := hmin (k - 1) hidx
  rw [show k - 1 + 1 = k by omega] at hfalse
  have htrue : checkBinomMultiple n k = true := checkBinomMultiple_eq_true_iff.mpr hmem
  rw [htrue] at hfalse
  contradiction

/-- Sanity check against the official `6 × 6` table in `OEIS A144871` Example section. -/
theorem A144871_table_check :
    ([1, 2, 3, 4, 5, 6].map (A144871 1) = [1, 1, 1, 1, 1, 1]) ∧
    ([1, 2, 3, 4, 5, 6].map (A144871 2) = [1, 1, 1, 1, 1, 1]) ∧
    ([1, 2, 3, 4, 5, 6].map (A144871 3) = [1, 2, 1, 1, 2, 1]) ∧
    ([1, 2, 3, 4, 5, 6].map (A144871 4) = [1, 1, 2, 1, 1, 2]) ∧
    ([1, 2, 3, 4, 5, 6].map (A144871 5) = [1, 2, 3, 4, 1, 1]) ∧
    ([1, 2, 3, 4, 5, 6].map (A144871 6) = [1, 2, 1, 1, 3, 3]) := by
  decide

/-- Sanity check of `A396574` and `A144872` for `n = 1..9` against official OEIS data. -/
theorem oeis_initial_terms_check :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9].map A396574 =
      [1, 2, 3, 8, 5, 72, 7, 32, 27]) ∧
    ([1, 2, 3, 4, 5, 6, 7, 8, 9].map A144872 =
      [1, 1, 3, 8, 5, 72, 7, 32, 27]) := by
  have h1 : A396574 1 = 1 := A396574_eq_of_minimal (by decide) (by decide)
  have h2 : A396574 2 = 2 := A396574_eq_of_minimal (by decide) (by decide)
  have h3 : A396574 3 = 3 := A396574_eq_of_minimal (by decide) (by decide)
  have h4 : A396574 4 = 8 := A396574_eq_of_minimal (by decide) (by decide)
  have h5 : A396574 5 = 5 := A396574_eq_of_minimal (by decide) (by decide)
  have h6 : A396574 6 = 72 := A396574_eq_of_minimal (by decide) (by decide)
  have h7 : A396574 7 = 7 := A396574_eq_of_minimal (by decide) (by decide)
  have h8 : A396574 8 = 32 := A396574_eq_of_minimal (by decide) (by decide)
  have h9 : A396574 9 = 27 := A396574_eq_of_minimal (by decide) (by decide)
  simp only [List.map]
  repeat' rw [A144872_eq_ite_A396574 (by omega)]
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

#print axioms A396574_eq_closedForm
#print axioms A144872_formula
#print axioms A144872_eq_ite_A396574
#print axioms mathar_conjecture_A396574_A144872
#print axioms A144871_table_check
#print axioms oeis_initial_terms_check

end ShadowBinomialPeriods
