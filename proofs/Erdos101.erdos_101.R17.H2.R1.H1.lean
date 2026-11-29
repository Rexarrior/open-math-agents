import OMAReductions.R_Erdos101_erdos_101_R17_H2_R1
import Mathlib

/-! Common neighbors of two heavy centers on distinct four-point lines. -/

namespace OMA.HeavyCenterPair

open EuclideanGeometry Finset
open scoped Classical BigOperators

-- The finite pair-counting lemma is adapted from @futurum-dev's proof of R9.H2.R2.H2.R1.H1 (#67549).

private theorem commonPair :
    ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ (α : Type) (V B : Finset α) (C : α → α → Prop),
        N ≤ V.card → c * V.card ≤ B.card →
        (∀ x ∈ B, c * V.card ≤ (V.filter (C x)).card) →
        ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ ∃ S ⊆ B, δ * V.card ≤ S.card ∧
          ∀ x ∈ S, C x u ∧ C x v := by
  intro c hc
  refine ⟨c ^ 3 / 2, by positivity, ⌈2 / c⌉₊ + 2, ?_⟩
  intro α V B C hN hB hdeg
  classical
  have hn2 : 2 ≤ V.card := by omega
  have hnR : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have hcn : (2 : ℝ) ≤ c * V.card := by
    have h1 : (2 / c : ℝ) ≤ ⌈2 / c⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 / c⌉₊ : ℕ) : ℝ) ≤ V.card := by exact_mod_cast (by omega : ⌈2 / c⌉₊ ≤ V.card)
    have h3 : 2 / c ≤ (V.card : ℝ) := h1.trans h2
    rw [div_le_iff₀ hc] at h3
    linarith
  have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := V.offDiag)
    (fun x p => C x p.1 ∧ C x p.2)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
  have eR : ∑ x ∈ B, ((V.offDiag.filter (fun p => C x p.1 ∧ C x p.2)).card : ℝ)
      = ∑ p ∈ V.offDiag, ((B.filter (fun x => C x p.1 ∧ C x p.2)).card : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) e
    push_cast at h
    exact h
  have hx : ∀ x ∈ B, c ^ 2 * (V.card : ℝ) ^ 2 / 2
      ≤ ((V.offDiag.filter (fun p => C x p.1 ∧ C x p.2)).card : ℝ) := by
    intro x hx
    have hsub : (V.filter (C x)).offDiag ⊆ V.offDiag.filter (fun p => C x p.1 ∧ C x p.2) := by
      intro p hp
      rw [Finset.mem_offDiag] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      rw [Finset.mem_filter] at h1 h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1.1, h2.1, h3⟩, h1.2, h2.2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.offDiag_card] at hcard
    have hd := hdeg x hx
    obtain ⟨d, hdd⟩ : ∃ d, d = (V.filter (C x)).card := ⟨_, rfl⟩
    rw [← hdd] at hcard hd
    have hdR : ((d * d - d : ℕ) : ℝ) = (d : ℝ) * d - d := by
      rw [Nat.cast_sub (Nat.le_mul_self d), Nat.cast_mul]
    have h4 : (d : ℝ) * d - d ≤ ((V.offDiag.filter (fun p => C x p.1 ∧ C x p.2)).card : ℝ) := by
      rw [← hdR]
      exact_mod_cast hcard
    have h5 : c * (V.card : ℝ) * (c * (V.card : ℝ)) ≤ (d : ℝ) * d :=
      mul_le_mul hd hd (by positivity) (by linarith)
    have h6 : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith [h4, h5, h6]
  have hsum : (B.card : ℝ) * (c ^ 2 * (V.card : ℝ) ^ 2 / 2)
      ≤ ∑ p ∈ V.offDiag, ((B.filter (fun x => C x p.1 ∧ C x p.2)).card : ℝ) := by
    have h := Finset.sum_le_sum hx
    rw [Finset.sum_const, nsmul_eq_mul, eR] at h
    exact h
  have hne : V.offDiag.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.offDiag_card]
    have := Nat.mul_le_mul_right V.card hn2
    omega
  obtain ⟨p, hp, hpge⟩ := Finset.exists_le_of_sum_le (s := V.offDiag)
    (f := fun _ => c ^ 3 * (V.card : ℝ) / 2)
    (g := fun p => ((B.filter (fun x => C x p.1 ∧ C x p.2)).card : ℝ)) hne (by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card]
      have h1 : ((V.card * V.card - V.card : ℕ) : ℝ) ≤ (V.card : ℝ) ^ 2 := by
        have h0 : V.card * V.card - V.card ≤ V.card * V.card := Nat.sub_le _ _
        calc ((V.card * V.card - V.card : ℕ) : ℝ) ≤ ((V.card * V.card : ℕ) : ℝ) := by
              exact_mod_cast h0
          _ = (V.card : ℝ) ^ 2 := by push_cast; ring
      calc ((V.card * V.card - V.card : ℕ) : ℝ) * (c ^ 3 * (V.card : ℝ) / 2)
          ≤ (V.card : ℝ) ^ 2 * (c ^ 3 * (V.card : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = c * (V.card : ℝ) * (c ^ 2 * (V.card : ℝ) ^ 2 / 2) := by ring
        _ ≤ (B.card : ℝ) * (c ^ 2 * (V.card : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hB (by positivity)
        _ ≤ _ := hsum)
  have hpge' : c ^ 3 * (V.card : ℝ) / 2 ≤ ((B.filter (fun x => C x p.1 ∧ C x p.2)).card : ℝ) := hpge
  rw [Finset.mem_offDiag] at hp
  obtain ⟨hu, hv, huv⟩ := hp
  refine ⟨p.1, hu, p.2, hv, huv, B.filter (fun x => C x p.1 ∧ C x p.2), Finset.filter_subset _ _,
    by linarith, fun x hx => (Finset.mem_filter.mp hx).2⟩

open OMA.R_Erdos101_erdos_101_R17_H2_R1
  (four_lines_finite line_card_eq_four line_eq_of_mem_of_mem deg_ncard_eq_filter_card)

private theorem neighborCount (S : Finset ℝ²) {b : ℝ²} :
    ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard ≤
      (S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card := by
  rw [deg_ncard_eq_filter_card]
  let F := (four_lines_finite S).toFinset.filter (fun L => b ∈ L)
  have hit (L : AffineSubspace ℝ ℝ²) (hL : L ∈ F) :
      ∃ q ∈ S, q ≠ b ∧ q ∈ L := by
    have four : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (mem_filter.mp hL).1
    have hcard : (S.filter (fun q => q ∈ L)).card = 4 := line_card_eq_four four
    have hpos : 0 < ((S.filter (fun q => q ∈ L)).erase b).card := by
      by_cases hi : b ∈ S.filter (fun q => q ∈ L)
      · rw [card_erase_of_mem hi, hcard]
        decide
      · rw [erase_eq_of_notMem hi, hcard]
        decide
    obtain ⟨q, hq⟩ := card_pos.mp hpos
    obtain ⟨hne, hq⟩ := mem_erase.mp hq
    exact ⟨q, (mem_filter.mp hq).1, hne, (mem_filter.mp hq).2⟩
  let p (L : AffineSubspace ℝ ℝ²) := if h : L ∈ F then (hit L h).choose else b
  have hp (L) (hL : L ∈ F) : p L ∈ S ∧ p L ≠ b ∧ p L ∈ L := by
    simpa only [p, dif_pos hL] using (hit L hL).choose_spec
  have hline (L) (hL : L ∈ F) : line[ℝ, b, p L] = L :=
    line_eq_of_mem_of_mem ((four_lines_finite S).mem_toFinset.mp (mem_filter.mp hL).1)
      (mem_filter.mp hL).2 (hp L hL).2.2 (hp L hL).2.1.symm
  refine card_le_card_of_injOn p (fun L hL => ?_) (fun L hL M hM h => ?_)
  · refine mem_filter.mpr ⟨(hp L hL).1, (hp L hL).2.1, ?_⟩
    rw [hline L hL]
    exact (four_lines_finite S).mem_toFinset.mp (mem_filter.mp hL).1
  · rw [← hline L hL, ← hline M hM, h]

-- The argument uses the five-free line cap from the accepted R3.H2.R3.H2.R3.H3.R1.H2.R1 reduction.
private theorem connectorCap (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! large
  obtain ⟨U,sub,five⟩ := exists_subset_card_eq (show 5 ≤ _ from large)
  apply cap (U : Set ℝ²) (coe_subset.mpr (sub.trans (filter_subset ..))) U.finite_toSet
    (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (sub hp)).2
  exact ⟨t,ht.symm⟩

end OMA.HeavyCenterPair

open OMA.HeavyCenterPair EuclideanGeometry Finset
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R17_H2_R1.H1 := by
  intro η hη
  let c : ℝ := η^2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨δ, hδ, M, pair⟩ := commonPair c hc
  refine ⟨δ / 2, by positivity, max M (⌈8 / δ⌉₊ + 1), ?_⟩
  intro S H hN hcap hHS hH hheavy
  let n : ℝ := S.card
  have hM : M ≤ S.card := (le_max_left _ _).trans hN
  have hN₂ : ⌈8 / δ⌉₊ + 1 ≤ S.card := (le_max_right _ _).trans hN
  have hn : 0 < n := Nat.cast_pos.mpr (by omega)
  have h8 : 8 ≤ δ * n := by
    have hceil : (⌈8 / δ⌉₊ : ℝ) ≤ n := by
      dsimp only [n]
      exact_mod_cast (show ⌈8 / δ⌉₊ ≤ S.card by omega)
    have h := (div_le_iff₀ hδ).mp ((Nat.le_ceil (8 / δ)).trans hceil)
    linarith only [h]
  let E (b x : ℝ²) := x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²)
  let A (x : ℝ²) := H.filter (fun b => E b x)
  let B := S.filter (fun x => c*n ≤ ((A x).card : ℝ))
  have hrow : ∀ b ∈ H, η * n ≤ ((S.filter (E b)).card : ℝ) := by
    intro b hb
    exact (hheavy b hb).trans (by exact_mod_cast neighborCount S (b := b))
  have hsum : (∑ b ∈ H, ((S.filter (E b)).card : ℝ)) =
      ∑ x ∈ S, ((A x).card : ℝ) := by
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := H) (t := S) E
    exact_mod_cast e
  have hlow : η ^ 2 * n ^ 2 ≤ ∑ x ∈ S, ((A x).card : ℝ) := by
    calc
      _ = (η*n)*(η*n) := by ring
      _ ≤ (H.card : ℝ)*(η*n) := mul_le_mul_of_nonneg_right hH (by positivity)
      _ = ∑ _b ∈ H, η*n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := hsum ▸ (sum_le_sum hrow)
  have hA (x : ℝ²) : ((A x).card : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast card_le_card ((filter_subset _ _).trans hHS : A x ⊆ S)
  have hup : (∑ x ∈ S, ((A x).card : ℝ)) ≤ B.card*n + c*n^2 := by
    calc
      _ ≤ ∑ x ∈ S, ((if x ∈ B then n else 0) + c*n) := by
        apply sum_le_sum
        intro x hx
        by_cases hxB : x ∈ B
        · rw [if_pos hxB]
          exact (hA x).trans (le_add_of_nonneg_right (by positivity))
        · rw [if_neg hxB, zero_add]
          exact le_of_not_ge (fun h => hxB (mem_filter.mpr ⟨hx, h⟩))
      _ = _ := by
        have same : S.filter (fun x => x ∈ B) = B := by
          ext x
          simp only [mem_filter]
          exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
        rw [sum_add_distrib, ← sum_filter, same, sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul]
        change (B.card : ℝ)*n + n*(c*n) = _
        ring
  have hB : c*n ≤ (B.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hn
    have heq : η^2 * n^2 = 2*(c*n*n) := by dsimp [c]; ring
    nlinarith only [hlow, hup, heq]
  let R (x b : ℝ²) := b ∈ H ∧ E b x
  obtain ⟨u, _, v, _, huv, T, hTB, hT, hcommon⟩ :=
    pair (ℝ²) S B R hM hB (by
      intro x hx
      refine (mem_filter.mp hx).2.trans (Nat.cast_le.mpr (card_le_card ?_))
      intro b hb
      obtain ⟨hbH, hbE⟩ := mem_filter.mp hb
      exact (@mem_filter ℝ² (R x) (fun q => Classical.propDecidable (R x q)) S b).mpr
        ⟨hHS hbH, hbH, hbE⟩)
  have hTne : T.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hδ hn).trans_le hT))
  obtain ⟨x₀,h₀⟩ := hTne
  have huH := (hcommon x₀ h₀).1.1
  have hvH := (hcommon x₀ h₀).2.1
  let U := T.filter (fun x => x ∉ line[ℝ,u,v])
  have hTsub : T ⊆ S := hTB.trans (filter_subset _ _)
  have hremoved : (T.filter (fun x => x ∈ line[ℝ,u,v])).card ≤ 4 :=
    (card_le_card (filter_subset_filter _ hTsub)).trans (connectorCap S hcap u v)
  have hsplit : ((T.filter (fun x => x ∈ line[ℝ,u,v])).card : ℝ) +
      U.card = T.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := T) (fun x => x ∈ line[ℝ,u,v]))
  have hremovedR : ((T.filter (fun x => x ∈ line[ℝ,u,v])).card : ℝ) ≤ 4 := by exact_mod_cast hremoved
  refine ⟨u, huH, v, hvH, huv, U, (filter_subset _ _).trans hTsub, ?_, ?_⟩
  · change δ / 2 * n ≤ (U.card : ℝ)
    linarith only [h8, hT, hsplit, hremovedR]
  · intro x hx
    obtain ⟨hxT, hxout⟩ := mem_filter.mp hx
    obtain ⟨⟨_, hxu, hLu⟩, ⟨_, hxv, hLv⟩⟩ := hcommon x hxT
    refine ⟨hxu, hxv, hLu, hLv, ?_⟩
    intro he
    have hvL : v ∈ line[ℝ,u,x] := by rw [he]; exact left_mem_affineSpan_pair ℝ v x
    have hUV := OMA.R_Erdos101_erdos_101_R17_H2_R1.line_eq_of_mem_of_mem
      hLu (left_mem_affineSpan_pair ℝ u x) hvL huv
    apply hxout
    rw [hUV]
    exact right_mem_affineSpan_pair ℝ u x
