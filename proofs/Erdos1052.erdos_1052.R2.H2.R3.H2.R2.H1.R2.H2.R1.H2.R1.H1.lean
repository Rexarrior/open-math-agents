import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R1.H2.R1
-- Credit: @Rexarrior

/-!
# Proof of `H1`: Kernel-Forest Collapse and Unified `103 (mod 120)` Trap Bound on `Qtrap`

1. **Kernel-Forest 2-Adic Collapse**: Partitioning `Sker \ Rker` into pairwise-disjoint child sets
   `C x = S.filter (· ∣ ordCompl[2] (1 + x))` and cancelling `2 ^ a * ∏ x ∈ S, x > 0` against full
   unitary balance establishes `2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) < 2 * c`.
2. **Unified `103 (mod 120)` Trap Bound**: Every `q ∈ Qtrap` satisfies `q ≥ 31 > 5`, `q % 3 = 1`,
   `q % 5 = 3`, `q % 8 = 7`, and `¬ (d q % 5 = 3 ∧ d q % 8 = 7)`. Under any unary prime shift
   `1 + y = 2 ^ j * x` in `S`, `x ≡ 103 [MOD 120]` forces `y ≡ 103 [MOD 120]`, so `Qtrap \ Sker`
   ascends along unary links to `PropTgt`, injectively because every internal predecessor `z = d y`
   satisfies `z % 5 = 3 ∧ z % 8 = 7`, contradicting `q ∈ Qtrap`.
-/

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1_H2_R1

/-- Product of distinct primes in a finite set divides `m` whenever each prime divides `m`. -/
lemma prod_primes_dvd_of_forall_dvd {A : Finset ℕ} {m : ℕ}
    (hp : ∀ p ∈ A, p.Prime) (hdvd : ∀ p ∈ A, p ∣ m) :
    (∏ p ∈ A, p) ∣ m := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hpP : p.Prime := hp p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hsD : ∀ q ∈ s, q ∣ m := fun q hq => hdvd q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      refine hpP.coprime_iff_not_dvd.mpr fun hqp => ?_
      exact hps (((hsP q hq).dvd_iff_eq hpP.ne_one).mp hqp ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s)) (ih hsP hsD)

/-- Invariance of `x > 5 ∧ x % 3 = 1 ∧ x % 5 = 3 ∧ x % 8 = 7` under any unary prime shift `ordCompl[2] (1 + y) = x`. -/
lemma unary_trap_step {x y : ℕ} (hy : y.Prime) (hy_odd : y ≠ 2)
    (hx5 : 5 < x) (hx3 : x % 3 = 1) (hx5m : x % 5 = 3)
    (hord : ordCompl[2] (1 + y) = x) :
    5 < y ∧ x < y ∧ y % 3 = 1 ∧ y % 5 = 3 ∧ y % 8 = 7 := by
  let j := (1 + y).factorization 2
  have hsplit : 2 ^ j * x = 1 + y := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + y) 2
    change 2 ^ j * ordCompl[2] (1 + y) = 1 + y at h
    rwa [hord] at h
  have hj_pos : 0 < j := by
    by_contra hj0
    have hjz : j = 0 := by omega
    rw [hjz, pow_zero, one_mul] at hsplit
    have h2y : 2 ∣ 1 + y := by
      rcases hy.eq_two_or_odd with heq | hmod
      · exact absurd heq hy_odd
      · exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + y ≠ 0) (hord.symm ▸ hsplit.symm ▸ h2y)
  have h2j_ge2 : 2 ≤ 2 ^ j := Nat.le_pow hj_pos
  have h2x_le : 2 * x ≤ 2 ^ j * x := Nat.mul_le_mul_right x h2j_ge2
  have hy_gt : x < y := by omega
  have hy5 : 5 < y := by omega
  have hy3_ne0 : y % 3 ≠ 0 := fun h => by
    have := (hy.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h); omega
  have hy5_ne0 : y % 5 ≠ 0 := fun h => by
    have := (hy.dvd_iff_eq (by decide : 5 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h); omega
  have hj_odd : j % 2 = 1 := by
    have hm3 := congrArg (fun n : ℕ => n % 3) hsplit
    change (2 ^ j * x) % 3 = (1 + y) % 3 at hm3
    rw [Nat.mul_mod, two_pow_mod_three, hx3] at hm3
    by_contra hje
    rw [if_pos (by omega : j % 2 = 0)] at hm3
    omega
  have hy3 : y % 3 = 1 := by
    have hm3 := congrArg (fun n : ℕ => n % 3) hsplit
    change (2 ^ j * x) % 3 = (1 + y) % 3 at hm3
    rw [Nat.mul_mod, two_pow_mod_three, if_neg (by omega : ¬ j % 2 = 0), hx3] at hm3
    omega
  have hj4_3 : j % 4 = 3 := by
    rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with h1 | h3
    · exfalso
      have hm5 := congrArg (fun n : ℕ => n % 5) hsplit
      change (2 ^ j * x) % 5 = (1 + y) % 5 at hm5
      rw [Nat.mul_mod, (two_pow_mod_five j).1 h1, hx5m] at hm5
      omega
    · exact h3
  have hy5m : y % 5 = 3 := by
    have hm5 := congrArg (fun n : ℕ => n % 5) hsplit
    change (2 ^ j * x) % 5 = (1 + y) % 5 at hm5
    rw [Nat.mul_mod, (two_pow_mod_five j).2 hj4_3, hx5m] at hm5
    omega
  have hj_ge3 : 3 ≤ j := by omega
  have h8_dvd : 8 ∣ 1 + y := by
    have h8_2j : 8 ∣ 2 ^ j := by simpa using Nat.pow_dvd_pow 2 hj_ge3
    exact h8_2j.trans ⟨x, hsplit.symm⟩
  have hy8 : y % 8 = 7 := by obtain ⟨m, hm⟩ := h8_dvd; omega
  exact ⟨hy5, hy_gt, hy3, hy5m, hy8⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  intro c a S hc ha b u uc uodd d E reaches Sker hp hbal
  let Rker := S.filter (fun r => r ∣ uodd)
  let C := fun x : ℕ => S.filter (fun y => y ∣ d x)
  have huc_pos : 0 < uc := Finset.prod_pos fun p _ => by positivity
  have huodd_pos : 0 < uodd := Nat.ordCompl_pos 2 huc_pos.ne'
  have hp1 : ∀ p ∈ S, p.Prime := fun p hpS => (hp p hpS).1
  -- PART 1: Kernel-Forest Collapse
  have hR_sub : Rker ⊆ Sker := by
    intro r hr
    obtain ⟨hrS, hru⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrS, r, hrS, hru, Relation.ReflTransGen.refl⟩
  have hR_no_parent : ∀ r ∈ Rker, ∀ x ∈ S, ¬ r ∣ d x := by
    intro r hr x hxS hrd
    obtain ⟨hrS, hru⟩ := Finset.mem_filter.mp hr
    have hrP : r.Prime := hp1 r hrS
    have hval := exact_prime_valuation_one hc ha hp hbal hrS
    change (2 ^ a + 1).factorization r + uodd.factorization r +
      ∑ z ∈ S, (d z).factorization r = 1 at hval
    have hvu : 1 ≤ uodd.factorization r :=
      (hrP.dvd_iff_one_le_factorization huodd_pos.ne').mp hru
    have hvx : 1 ≤ (d x).factorization r :=
      (hrP.dvd_iff_one_le_factorization (Nat.ordCompl_pos 2 (by omega : 1 + x ≠ 0)).ne').mp hrd
    have hle : (d x).factorization r ≤ ∑ z ∈ S, (d z).factorization r :=
      Finset.single_le_sum (f := fun z => (d z).factorization r) (fun _ _ => Nat.zero_le _) hxS
    omega
  have hbiUnion : Sker.biUnion C = Sker \ Rker := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨x, hxKer, hyC⟩
      obtain ⟨hxS, t, htS, htu, hxt⟩ := Finset.mem_filter.mp hxKer
      obtain ⟨hyS, hyd⟩ := Finset.mem_filter.mp hyC
      have hylt : y < x := lt_of_dvd_ordCompl ha hp hyS hxS hyd
      have hyt : reaches y t := Relation.ReflTransGen.head ⟨hyS, hxS, hylt, hyd⟩ hxt
      exact ⟨Finset.mem_filter.mpr ⟨hyS, t, htS, htu, hyt⟩, fun hyR => hR_no_parent y hyR x hxS hyd⟩
    · rintro ⟨hyKer, hyNotR⟩
      obtain ⟨hyS, t, htS, htu, hyt⟩ := Finset.mem_filter.mp hyKer
      rcases hyt.cases_head with rfl | ⟨x, ⟨_, hxS, _, hyd⟩, hxt⟩
      · exact absurd (Finset.mem_filter.mpr ⟨hyS, htu⟩) hyNotR
      · exact ⟨x, Finset.mem_filter.mpr ⟨hxS, t, htS, htu, hxt⟩, Finset.mem_filter.mpr ⟨hyS, hyd⟩⟩
  have hdisj : (Sker : Set ℕ).PairwiseDisjoint C := by
    intro x₁ hx₁ x₂ hx₂ hne
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => hne ?_
    obtain ⟨hyS, hd₁⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp hy₂
    exact unique_shift_parent hc ha hp hbal hyS
      (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1 hd₁ hd₂
  have hvertex : ∀ x ∈ Sker, 2 ^ ((1 + x).factorization 2) * (∏ y ∈ C x, y) ≤ 1 + x := by
    intro x _
    have hd_pos : 0 < d x := Nat.ordCompl_pos 2 (by omega : 1 + x ≠ 0)
    have hprod_dvd : (∏ y ∈ C x, y) ∣ d x :=
      prod_primes_dvd_of_forall_dvd
        (fun y hy => hp1 y (Finset.mem_filter.mp hy).1)
        (fun y hy => (Finset.mem_filter.mp hy).2)
    calc
      2 ^ ((1 + x).factorization 2) * (∏ y ∈ C x, y)
        ≤ 2 ^ ((1 + x).factorization 2) * d x := Nat.mul_le_mul_left _ (Nat.le_of_dvd hd_pos hprod_dvd)
      _ = 1 + x := Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2
  have hprod_ker0 :
      (2 ^ ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ y ∈ Sker \ Rker, y) ≤ ∏ x ∈ Sker, (1 + x) := by
    have hp_le := Finset.prod_le_prod' hvertex
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_biUnion hdisj, hbiUnion] at hp_le
    exact hp_le
  have hprod_ker :
      (2 ^ ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x) ≤
        (∏ r ∈ Rker, r) * (∏ x ∈ Sker, (1 + x)) := by
    have hm := Nat.mul_le_mul_right (∏ r ∈ Rker, r) hprod_ker0
    rw [mul_assoc, Finset.prod_sdiff hR_sub] at hm
    simpa [mul_comm, mul_left_comm, mul_assoc] using hm
  have hroots_le : 2 ^ (uc.factorization 2) * (∏ r ∈ Rker, r) ≤ uc := by
    have hrdvd : (∏ r ∈ Rker, r) ∣ uodd :=
      prod_primes_dvd_of_forall_dvd
        (fun r hr => hp1 r (Finset.mem_filter.mp hr).1)
        (fun r hr => (Finset.mem_filter.mp hr).2)
    calc
      2 ^ (uc.factorization 2) * (∏ r ∈ Rker, r)
        ≤ 2 ^ (uc.factorization 2) * uodd := Nat.mul_le_mul_left _ (Nat.le_of_dvd huodd_pos hrdvd)
      _ = uc := Nat.ordProj_mul_ordCompl_eq_self uc 2
  have hker_uc :
      2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x) ≤
        uc * (∏ x ∈ Sker, (1 + x)) := by
    calc
      2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)
        = 2 ^ (uc.factorization 2) *
            ((2 ^ ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) := by rw [pow_add]; ring
      _ ≤ 2 ^ (uc.factorization 2) * ((∏ r ∈ Rker, r) * (∏ x ∈ Sker, (1 + x))) :=
          Nat.mul_le_mul_left _ hprod_ker
      _ = (2 ^ (uc.factorization 2) * (∏ r ∈ Rker, r)) * (∏ x ∈ Sker, (1 + x)) := by ring
      _ ≤ uc * (∏ x ∈ Sker, (1 + x)) := Nat.mul_le_mul_right _ hroots_le
  have hSker_sub : Sker ⊆ S := Finset.filter_subset _ S
  let Scomp := S \ Sker
  have hcomp_pos : 0 < ∏ x ∈ Scomp, x :=
    Finset.prod_pos fun x hx => (hp1 x (Finset.sdiff_subset hx)).pos
  have hker_pos : 0 < ∏ x ∈ Sker, x :=
    Finset.prod_pos fun x hx => (hp1 x (hSker_sub hx)).pos
  have hcomp_strict : 2 ^ a * (∏ x ∈ Scomp, x) < (2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x)) := by
    calc
      2 ^ a * (∏ x ∈ Scomp, x)
        < (2 ^ a + 1) * (∏ x ∈ Scomp, x) :=
          Nat.mul_lt_mul_of_pos_right (by omega : 2 ^ a < 2 ^ a + 1) hcomp_pos
      _ ≤ (2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x)) :=
          Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun x _ => by omega)
  have hA_pos : 0 < 2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x) :=
    Nat.mul_pos (by positivity) hker_pos
  have hprod_strict :
      (2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) *
        (2 ^ a * (∏ x ∈ Scomp, x)) <
      (uc * (∏ x ∈ Sker, (1 + x))) * ((2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x))) := by
    calc
      (2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) *
          (2 ^ a * (∏ x ∈ Scomp, x))
        < (2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) *
            ((2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x))) :=
          Nat.mul_lt_mul_of_pos_left hcomp_strict hA_pos
      _ ≤ (uc * (∏ x ∈ Sker, (1 + x))) * ((2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x))) :=
          Nat.mul_le_mul_right _ hker_uc
  have hu_eq : u = (2 ^ a + 1) * uc := sigma_power_two_times (by omega : 0 < a) hc
  have hlhs_eq :
      (2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) *
        (2 ^ a * (∏ x ∈ Scomp, x)) =
      2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (2 ^ a * ∏ x ∈ S, x) := by
    calc
      (2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) *
          (2 ^ a * (∏ x ∈ Scomp, x))
        = 2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) *
            (2 ^ a * ((∏ x ∈ Scomp, x) * (∏ x ∈ Sker, x))) := by ring
      _ = 2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) *
            (2 ^ a * ∏ x ∈ S, x) := by rw [Finset.prod_sdiff hSker_sub]
  have hrhs_eq :
      (uc * (∏ x ∈ Sker, (1 + x))) * ((2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x))) =
      (2 * c) * (2 ^ a * ∏ x ∈ S, x) := by
    calc
      (uc * (∏ x ∈ Sker, (1 + x))) * ((2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x)))
        = ((2 ^ a + 1) * uc) * ((∏ x ∈ Scomp, (1 + x)) * (∏ x ∈ Sker, (1 + x))) := by ring
      _ = u * (∏ x ∈ S, (1 + x)) := by rw [← hu_eq, Finset.prod_sdiff hSker_sub]
      _ = (2 * b) * (∏ x ∈ S, x) := hbal
      _ = (2 * c) * (2 ^ a * ∏ x ∈ S, x) := by dsimp [b]; ring
  rw [hlhs_eq, hrhs_eq] at hprod_strict
  have hker_collapse : 2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) < 2 * c :=
    Nat.lt_of_mul_lt_mul_right hprod_strict
  -- PART 2: Unified `103 (mod 120)` Trap Bound on `Qtrap`
  refine ⟨hker_collapse, ?_⟩
  let Qtrap := E.filter (fun q => q % 3 = 1 ∧ q % 5 = 3 ∧ ¬ (d q % 5 = 3 ∧ d q % 8 = 7))
  let QKer := Qtrap.filter (fun q => q ∈ Sker)
  let QSeed := Qtrap.filter (fun q => q ∉ Sker)
  have hQ_part : Qtrap.card = QKer.card + QSeed.card :=
    (Finset.card_filter_add_card_filter_not (s := Qtrap) (p := fun q => q ∈ Sker)).symm
  have h5_QKer : 5 * QKer.card ≤ ∑ x ∈ Sker, (1 + x).factorization 2 := by
    calc
      5 * QKer.card = ∑ _q ∈ QKer, 5 := by simp [Nat.mul_comm]
      _ ≤ ∑ q ∈ QKer, (1 + q).factorization 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h32 : 32 ∣ 1 + q :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : 1 + q ≠ 0)).mp h32
      _ ≤ ∑ x ∈ Sker, (1 + x).factorization 2 :=
        Finset.sum_le_sum_of_subset (fun q hq => (Finset.mem_filter.mp hq).2)
  have hlt_pow : uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2 <
      2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) :=
    Nat.lt_two_pow_self
  have hQKer_le : QKer.card ≤ (2 * c) / 5 := by omega
  let PropTgt := S.filter (fun y => ∃ w ∈ S, y ∣ d w ∧ d w ≠ y)
  let uStep := fun x y : ℕ =>
    x ∈ S ∧ y ∈ S ∧ x < y ∧ d y = x ∧ x % 5 = 3 ∧ x % 8 = 7 ∧ y % 5 = 3 ∧ y % 8 = 7
  have hQ_res : ∀ q ∈ Qtrap, 5 < q ∧ q % 3 = 1 ∧ q % 5 = 3 ∧ q % 8 = 7 := by
    intro q hq
    obtain ⟨hqE, hq3, hq5, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, _, h32⟩ := Finset.mem_filter.mp hqE
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + q) h32
    have hq8 : q % 8 = 7 := by obtain ⟨m, hm⟩ := h32; omega
    exact ⟨by omega, hq3, hq5, hq8⟩
  have hSker_down : ∀ x y : ℕ, x ∈ S → y ∈ Sker → x ∣ d y → x ∈ Sker := by
    intro x y hxS hyKer hxd
    obtain ⟨hyS, t, htS, htu, hyt⟩ := Finset.mem_filter.mp hyKer
    have hxlt : x < y := lt_of_dvd_ordCompl ha hp hxS hyS hxd
    exact Finset.mem_filter.mpr ⟨hxS, t, htS, htu,
      Relation.ReflTransGen.head ⟨hxS, hyS, hxlt, hxd⟩ hyt⟩
  let Msup := S.sup id
  have hex_exit_aux : ∀ k : ℕ, ∀ x ∈ S, Msup - x = k → x ∉ Sker →
      5 < x → x % 3 = 1 → x % 5 = 3 → x % 8 = 7 →
      ∃ y ∈ PropTgt, Relation.ReflTransGen uStep x y := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hxS hk hxNotKer hx5 hx3 hx5m hx8
      have hxM : x ≤ Msup := Finset.le_sup (f := id) hxS
      have hxP : x.Prime := hp1 x hxS
      have hx_not_seed : ¬ x ∣ 2 ^ a + 1 := seed_avoid_mod_eight_seven hxP hx8
      have hx_not_uodd : ¬ x ∣ uodd := fun hxu =>
        hxNotKer (Finset.mem_filter.mpr ⟨hxS, x, hxS, hxu, Relation.ReflTransGen.refl⟩)
      have hval := exact_prime_valuation_one hc ha hp hbal hxS
      change (2 ^ a + 1).factorization x + uodd.factorization x +
        ∑ z ∈ S, (d z).factorization x = 1 at hval
      have hv_s0 : (2 ^ a + 1).factorization x = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hx_not_seed
      have hv_u0 : uodd.factorization x = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hx_not_uodd
      have hsum1 : ∑ z ∈ S, (d z).factorization x = 1 := by omega
      have hex_w : ∃ w ∈ S, (d w).factorization x ≠ 0 := by
        by_contra! hall0
        have h0 : ∑ z ∈ S, (d z).factorization x = 0 := Finset.sum_eq_zero hall0
        omega
      obtain ⟨w, hwS, hvw_ne⟩ := hex_w
      have hx_dvd_w : x ∣ d w :=
        (hxP.dvd_iff_one_le_factorization
          (Nat.ordCompl_pos 2 (by omega : 1 + w ≠ 0)).ne').mpr (Nat.pos_of_ne_zero hvw_ne)
      by_cases heq_w : d w = x
      · have hw_ne2 : w ≠ 2 := prime_mem_ne_two ha hp hwS
        obtain ⟨hw5, hxw_lt, hw3, hw5m, hw8⟩ :=
          unary_trap_step (hp1 w hwS) hw_ne2 hx5 hx3 hx5m heq_w
        have hwM : w ≤ Msup := Finset.le_sup (f := id) hwS
        have hwNotKer : w ∉ Sker := fun hwK => hxNotKer (hSker_down x w hxS hwK hx_dvd_w)
        obtain ⟨y, hyP, hwy⟩ := ih (Msup - w) (by omega) w hwS rfl hwNotKer hw5 hw3 hw5m hw8
        exact ⟨y, hyP, Relation.ReflTransGen.head ⟨hxS, hwS, hxw_lt, heq_w, hx5m, hx8, hw5m, hw8⟩ hwy⟩
      · exact ⟨x, Finset.mem_filter.mpr ⟨hxS, w, hwS, hx_dvd_w, heq_w⟩,
          Relation.ReflTransGen.refl⟩
  have hex_exit : ∀ q ∈ QSeed, ∃ y ∈ PropTgt, Relation.ReflTransGen uStep q y := by
    intro q hq
    obtain ⟨hqQ, hqNotKer⟩ := Finset.mem_filter.mp hq
    have hqS : q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hqQ).1).1
    obtain ⟨hq5, hq3, hq5m, hq8⟩ := hQ_res q hqQ
    exact hex_exit_aux (Msup - q) q hqS rfl hqNotKer hq5 hq3 hq5m hq8
  have hback_unique : ∀ y : ℕ, ∀ q₁ ∈ QSeed, ∀ q₂ ∈ QSeed,
      Relation.ReflTransGen uStep q₁ y → Relation.ReflTransGen uStep q₂ y → q₁ = q₂ := by
    intro y
    induction y using Nat.strong_induction_on with
    | h y ih =>
      intro q₁ hq₁ q₂ hq₂ hpath₁ hpath₂
      rcases hpath₁.cases_tail with rfl | ⟨z₁, hz₁_path, hz₁_step⟩
      · rcases hpath₂.cases_tail with rfl | ⟨z₂, _, hz₂_step⟩
        · rfl
        · exfalso
          have hnot37 : ¬ (d y % 5 = 3 ∧ d y % 8 = 7) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2.2.2
          have heq_z₂ : d y = z₂ := hz₂_step.2.2.2.1
          exact hnot37 ⟨heq_z₂ ▸ hz₂_step.2.2.2.2.1, heq_z₂ ▸ hz₂_step.2.2.2.2.2.1⟩
      · rcases hpath₂.cases_tail with rfl | ⟨z₂, hz₂_path, hz₂_step⟩
        · exfalso
          have hnot37 : ¬ (d y % 5 = 3 ∧ d y % 8 = 7) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2.2.2
          have heq_z₁ : d y = z₁ := hz₁_step.2.2.2.1
          exact hnot37 ⟨heq_z₁ ▸ hz₁_step.2.2.2.2.1, heq_z₁ ▸ hz₁_step.2.2.2.2.2.1⟩
        · have hz_eq : z₁ = z₂ := hz₁_step.2.2.2.1.symm.trans hz₂_step.2.2.2.1
          subst hz_eq
          exact ih z₁ hz₁_step.2.2.1 q₁ hq₁ q₂ hq₂ hz₁_path hz₂_path
  let exitOf : ℕ → ℕ := fun q =>
    if h : q ∈ QSeed then Classical.choose (hex_exit q h) else 0
  have hmaps : Set.MapsTo exitOf (QSeed : Set ℕ) (PropTgt : Set ℕ) := by
    intro q hq
    have hq' : q ∈ QSeed := Finset.mem_coe.mp hq
    simp only [exitOf, dif_pos hq']
    exact Finset.mem_coe.mpr (Classical.choose_spec (hex_exit q hq')).1
  have hinj_exit : Set.InjOn exitOf (QSeed : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hq₁' : q₁ ∈ QSeed := Finset.mem_coe.mp hq₁
    have hq₂' : q₂ ∈ QSeed := Finset.mem_coe.mp hq₂
    simp only [exitOf, dif_pos hq₁', dif_pos hq₂'] at heq
    have hp₁ := (Classical.choose_spec (hex_exit q₁ hq₁')).2
    have hp₂ := (Classical.choose_spec (hex_exit q₂ hq₂')).2
    rw [← heq] at hp₂
    exact hback_unique _ q₁ hq₁' q₂ hq₂' hp₁ hp₂
  have hQSeed_le : QSeed.card ≤ PropTgt.card :=
    Finset.card_le_card_of_injOn exitOf hmaps hinj_exit
  have hPropTgt_le : PropTgt.card ≤ 2 * ArithmeticFunction.cardFactors c +
      2 * (S.filter (fun m => d m = 1)).card :=
    proper_targets_bound hc.pos.ne' hp1
      (fun p hpS hd => (hp p hpS).2 (dvd_mul_of_dvd_right hd _))
      (odd_demands_divide hbal)
      (fun y hy => Finset.mem_filter.mp hy)
  change Qtrap.card ≤ _
  omega
