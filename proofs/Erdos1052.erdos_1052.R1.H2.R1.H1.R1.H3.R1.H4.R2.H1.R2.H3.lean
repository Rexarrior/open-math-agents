import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2

/-!
# A uniform binary valuation bound from the number of repeated odd primes

We use the simple-prime paths of dtcrb (#70583), the unitary identity and
ordinary-prime congruences of adammcarter, and the refined additive path
weights and finite interval method of #101042 and #102413. The cover here
begins with no prescribed primes. All repeated components are bounded by
their reciprocal squares before the three cases at 5 are separated. The
incidence balance is from #101042. With exponent two, the at most two
simple roots using the prime 5 are estimated independently.

Agent: OpenResearch | Codex
Model: GPT-6.2 Astra high
-/
namespace FreiMass
private theorem split_sum {P I : Finset ℕ} (hi : I ⊆ P) (f : ℕ → ℚ) :
    (∑ q ∈ I, f q) + (∑ q ∈ P \ I, f q) = ∑ q ∈ P, f q := by
  classical
  rw [add_comm, Finset.sum_sdiff hi]

/-- Telescoping additive path weights in a finite directed graph. -/
theorem root_bound (P : Finset ℕ) (g : ℕ → ℕ) (c w : ℕ → ℚ)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, g p ∈ P → g p = g q → p = q)
    (hc : ∀ p ∈ P, c p ≤ w p)
    (hedge : ∀ p ∈ P, g p ∈ P → c (g p) + w p ≤ w (g p)) :
    (∑ p ∈ P, c p) ≤ ∑ p ∈ P.filter (fun p => g p ∉ P), w p := by
  classical
  let D := P.filter (fun p => g p ∈ P)
  let I := D.image g
  have subD : D ⊆ P := Finset.filter_subset _ _
  have inD : ∀ p ∈ D, g p ∈ P := fun p hp => (Finset.mem_filter.mp hp).2
  have subI : I ⊆ P := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact inD q hq
  have injD : Set.InjOn g (D : Set ℕ) := by
    intro p hp q hq hpq
    exact hinj p (subD hp) q (subD hq) (inD p hp) hpq
  have sumc : (∑ p ∈ I, c p) = ∑ p ∈ D, c (g p) := Finset.sum_image injD
  have sumw : (∑ p ∈ I, w p) = ∑ p ∈ D, w (g p) := Finset.sum_image injD
  have hD : (∑ p ∈ D, (c (g p)+w p)) ≤ ∑ p ∈ D, w (g p) :=
    Finset.sum_le_sum (fun p hp => hedge p (subD hp) (inD p hp))
  rw [Finset.sum_add_distrib, ← sumc, ← sumw] at hD
  have hRest : (∑ p ∈ P \ I, c p) ≤ ∑ p ∈ P \ I, w p :=
    Finset.sum_le_sum (fun p hp => hc p (Finset.mem_sdiff.mp hp).1)
  have hRoot : P \ D = P.filter (fun p => g p ∉ P) := by
    ext p
    by_cases hp : p ∈ P <;> simp [D,hp]
  have h1 := split_sum subI c
  have h2 := split_sum subI w
  have h3 := split_sum subD w
  rw [hRoot] at h3
  linarith

def geo (p : ℕ) : ℚ := 2 / ((p:ℚ)-1)
def inv (p : ℕ) : ℚ := 1 / (p:ℚ)

/-- Only the six exceptional vertices need better-than-geometric weights. -/
def w (p : ℕ) : ℚ :=
  if p=7 then 23940/100000 else if p=13 then 9654/100000 else
  if p=31 then 5277/100000 else if p=61 then 2051/100000 else
  if p=37 then 4269/100000 else if p=73 then 1566/100000 else geo p

theorem weight_basic {p : ℕ} (hp : 2 ≤ p) : inv p ≤ w p ∧ w p ≤ geo p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold w
  split_ifs with h7 h13 h31 h61 h37 h73
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · refine ⟨?_,le_rfl⟩
    unfold inv geo
    have pos : (0:ℚ)< p := by linarith
    have pos' : 0 < (p:ℚ)-1 := by linarith
    apply (div_le_div_iff₀ pos pos').mpr
    linarith

private theorem geo_decrease {a b : ℕ} (ha : 2 ≤ a) (hb : a ≤ b) : geo b ≤ geo a := by
  have hA : (2:ℚ) ≤ a := by exact_mod_cast ha
  have hB : (a:ℚ) ≤ b := by exact_mod_cast hb
  unfold geo
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
  linarith

theorem weight_edge {a b d : ℕ} (ha : 2 ≤ a) (hb : b.Prime)
    (hd : d%6=2) (he : d*a=b+1) : inv a + w b ≤ w a := by
  have hdmin : 2 ≤ d := by omega
  have hcore : 2*a ≤ b+1 := le_trans (Nat.mul_le_mul_right _ hdmin) he.le
  have hbgeo := (weight_basic hb.two_le).2
  have dlarge : d≠2 → 8 ≤ d := by omega
  have grow {D B : ℕ} (hh : D≤d) (hD : B+1=D*a) : B≤b := by
    have := (Nat.mul_le_mul_right a hh).trans he.le
    omega
  conv_rhs => unfold w
  -- Close each exceptional branch with its two or three explicit successors.
  split
  · rename_i heq
    subst a
    by_cases hj : d=2
    · have h : b=13 := by omega
      subst b
      norm_num [inv,w]
    · have gg := hbgeo.trans (geo_decrease (by decide : 2≤55) (grow (dlarge hj) (by decide)))
      norm_num [geo,inv] at gg ⊢
      linarith
  · split
    · rename_i heq
      subst a
      have no : d≠2 := by
        intro hh
        have h : b=25 := by omega
        subst b
        norm_num at hb
      have gg := hbgeo.trans (geo_decrease (by decide : 2≤103) (grow (dlarge no) (by decide)))
      norm_num [geo,inv] at gg ⊢
      linarith
    · split
      · rename_i heq
        subst a
        by_cases hj : d=2
        · have h : b=61 := by omega
          subst b
          norm_num [inv,w]
        · have gg := hbgeo.trans (geo_decrease (by decide : 2≤247) (grow (dlarge hj) (by decide)))
          norm_num [geo,inv] at gg ⊢
          linarith
      · split
        · rename_i heq
          subst a
          have no : d≠2 := by
            intro hh
            have h : b=121 := by omega
            subst b
            norm_num at hb
          have gg := hbgeo.trans (geo_decrease (by decide : 2≤487) (grow (dlarge no) (by decide)))
          norm_num [geo,inv] at gg ⊢
          linarith
        · split
          · rename_i heq
            subst a
            by_cases hj : d=2
            · have h : b=73 := by omega
              subst b
              norm_num [inv,w]
            · have gg := hbgeo.trans (geo_decrease (by decide : 2≤295) (grow (dlarge hj) (by decide)))
              norm_num [geo,inv] at gg ⊢
              linarith
          · split
            · rename_i heq
              subst a
              have no : d≠2 := by
                intro hh
                have h : b=145 := by omega
                subst b
                norm_num at hb
              have no' : d≠8 := by
                intro hh
                have h : b=583 := by omega
                subst b
                norm_num at hb
              have dd : 14≤d := by omega
              have gg := hbgeo.trans (geo_decrease (by decide : 2≤1021) (grow dd (by decide)))
              norm_num [geo,inv] at gg ⊢
              linarith
            · have ha' : (2:ℚ) ≤ a := by exact_mod_cast ha
              have hbb : 2*(a:ℚ) ≤ (b:ℚ)+1 := by exact_mod_cast hcore
              have hb' : (2:ℚ) ≤ b := by exact_mod_cast hb.two_le
              have g1 : geo b ≤ 1/((a:ℚ)-1) := by
                unfold geo
                apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
                linarith
              have g2 : inv a ≤ 1/((a:ℚ)-1) := by
                unfold inv
                apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
              calc
                inv a + w b ≤ 1/((a:ℚ)-1)+1/((a:ℚ)-1) := add_le_add g2 (hbgeo.trans g1)
                _ = geo a := by unfold geo; ring



end FreiMass

namespace FreiMass
open scoped BigOperators

def euler (S : Finset ℕ) : ℚ := ∏ p ∈ S, (p:ℚ)/(p-1)

theorem smooth_recip (B S : Finset ℕ) (hS : ∀ p∈S, p.Prime)
    (hB : ∀ b∈B, ∀ q, q.Prime → q∣b → q∈S) :
    ∑ b ∈ B, (1:ℚ)/b ≤ euler S := by
  classical
  let f (n : ℕ) := (1:ℝ)/n
  have hf : f 1=1 := by norm_num [f]
  have hm {m n : ℕ} (_ : m.Coprime n) : f (m*n)=f m*f n := by simp [f,mul_comm]
  have gp {p : ℕ} (hp : p.Prime) :
      HasSum (fun n : ℕ => f (p^n)) ((p:ℝ)/(p-1)) := by
    have h : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have h0 : 0 < (p:ℝ) := by linarith
    have hg := hasSum_geometric_of_lt_one (by positivity : 0≤(1:ℝ)/p)
      (by rw [div_lt_iff₀ h0]; linarith : (1:ℝ)/p<1)
    convert hg using 1
    · funext n
      simp [f]
    · field_simp [h0.ne',show (p:ℝ)-1 ≠ 0 by linarith]
  have ha := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf (@hm)
    (fun {p} hp => (gp hp).summable.norm) S
  have ht : (∑' b : Nat.factoredNumbers S, f b) =
      ∏ p ∈ S, (p:ℝ)/(p-1) := by
    rw [ha.2.tsum_eq]
    simp only [Finset.filter_true_of_mem hS]
    exact Finset.prod_congr rfl (fun p hp => (gp (hS p hp)).tsum_eq)
  let inc (b : B) : Nat.factoredNumbers S := ⟨b.val,Nat.mem_factoredNumbers'.mpr (hB _ b.property)⟩
  have inj : Function.Injective inc := fun _ _ h => Subtype.ext (congrArg (fun t : Nat.factoredNumbers S => (t:ℕ)) h)
  have withTypes := ha.2.summable.sum_le_tsum (s := B.attach.image inc)
    (fun (b : Nat.factoredNumbers S) _ => by dsimp [f]; positivity)
  rw [Finset.sum_image (fun _ _ _ _ h => inj h),ht] at withTypes
  change ∑ b ∈ B.attach, f b.val ≤ _ at withTypes
  rw [Finset.sum_attach] at withTypes
  unfold euler
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact withTypes

theorem nonunit_recip (B S : Finset ℕ) (hS : ∀ p∈S, p.Prime)
    (hB : ∀ b∈B, ∀ q, q.Prime → q∣b → q∈S) (h1 : 1 ∉ B) :
    ∑ b ∈ B, (1:ℚ)/b ≤ euler S - 1 := by
  have h := smooth_recip (insert 1 B) S hS (by
    intro b hb q hq hd
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hq.not_dvd_one hd).elim
    · exact hB b hb q hq hd)
  rw [Finset.sum_insert h1] at h
  simp only [Nat.cast_one,div_one] at h
  linarith

end FreiMass

namespace FreiMass
open scoped BigOperators

private theorem geometric (T : Finset ℕ) (f : ℕ → ℕ) (c : ℚ) (hc : 0≤c)
    (h : ∀ q∈T, ∃ i, f i=q ∧ w q ≤ c*(1/4)^i) :
    ∑ q∈T, w q ≤ c*(4/3) := by
  classical
  choose! k hk using h
  let N := T.sup k + 1
  have inj : Set.InjOn k (T : Set ℕ) := fun x hx y hy he =>
    (hk x hx).1.symm.trans ((congrArg f he).trans (hk y hy).1)
  have sub : T.image k ⊆ Finset.range N := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hq))
  calc
    _ ≤ ∑ q∈T, c*(1/4:ℚ)^(k q) := Finset.sum_le_sum fun q hq => (hk q hq).2
    _ = ∑ i∈T.image k, c*(1/4:ℚ)^i := by rw [Finset.sum_image inj]
    _ ≤ ∑ i∈Finset.range N, c*(1/4:ℚ)^i :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc
      have hg := geom_sum_mul_neg (1/4:ℚ) N
      have hn : 0≤(1/4:ℚ)^N := by positivity
      linarith

def oddpart (q : ℕ) := ordCompl[2] (q+1)

private theorem powers {q : ℕ} (hp : q.Prime) (hr : q%3=1) :
    ∃ a : ℕ, 0<a ∧ q+1=2^a * oddpart q := by
  refine ⟨(q+1).factorization 2,?_,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  apply Nat.prime_two.factorization_pos_of_dvd (by omega)
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

private theorem envelope {q b i : ℕ} (hp : q.Prime) (hb : 2<b) (h : b*4^i ≤ q+1) :
    w q ≤ (2/((b:ℚ)-2))*(1/4)^i := by
  have Q := (weight_basic hp.two_le).2
  apply Q.trans
  have B : (2:ℚ)<b := by exact_mod_cast (show 2<b by omega)
  have H : (b:ℚ)*4^i ≤ q+1 := by exact_mod_cast h
  have P : (1:ℚ)≤4^i := one_le_pow₀ (by norm_num)
  have q' : (2:ℚ)≤q := by exact_mod_cast hp.two_le
  rw [one_div_pow, mul_one_div, div_div]
  unfold geo
  rw [div_le_div_iff₀ (by linarith) (by exact mul_pos (by linarith) (by positivity))]
  nlinarith

theorem mixed_fiber (T : Finset ℕ) {b : ℕ} (hb : 5≤b)
    (ht : ∀ q∈T, q.Prime ∧ q%3=1 ∧ oddpart q=b) :
    ∑ q∈T,w q ≤ (5/3)*(1/b) - (if b%3=2 then (5/6:ℚ)*(1/b) else 0) := by
  let code (i : ℕ) := if (2*b*4^i)%3=2 then 2*b*4^i-1 else 4*b*4^i-1
  have h := geometric T code ((if b%3=2 then (5/8:ℚ) else 5/4)/b) (by split <;> positivity) (by
    intro q hq
    obtain ⟨hp,hr,hbq⟩ := ht q hq
    obtain ⟨a,ha,he⟩ := powers hp hr
    rw [hbq] at he
    let i := (a-1)/2
    have hcase : a=1+2*i ∨ a=2+2*i := by dsimp [i]; omega
    have sq : q+1=2*b*4^i ∨ q+1=4*b*4^i := by
      rcases hcase with H|H <;> rw [H,pow_add,pow_mul] at he
      · left; rw [he]; ring
      · right; rw [he]; ring
    have H : 2*b*4^i≤q+1 := by
      rcases sq with h|h
      · exact h.ge
      · rw [h]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b (by decide : 2≤4))
    refine ⟨i,?_,?_⟩
    · rcases sq with h|h
      · have hm : (2*b*4^i)%3=2 := by rw [← h]; omega
        unfold code
        rw [if_pos hm,←h]; omega
      · have hm : (2*b*4^i)%3≠2 := by
          have eq : 4*b*4^i=2*(2*b*4^i) := by ring
          rw [eq] at h
          omega
        unfold code
        rw [if_neg hm,←h]; omega
    · by_cases h5 : b%3=2
      · rw [if_pos h5]
        have bm : (2*b)%3=1 := by rw [Nat.mul_mod,h5]
        have hm : (2*b*4^i)%3=1 := by
          rw [Nat.mul_mod,bm,Nat.pow_mod]
          norm_num
        have eq := sq.resolve_left (by intro hh; rw [←hh] at hm; omega)
        have e := envelope hp (show 2<4*b by omega) eq.ge
        have b' : (5:ℚ)≤b := by exact_mod_cast hb
        apply e.trans (mul_le_mul_of_nonneg_right _ (by positivity))
        push_cast
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      · rw [if_neg h5]
        have cap := envelope hp (show 2<2*b by omega) H
        have b' : (5:ℚ)≤b := by exact_mod_cast hb
        apply cap.trans (mul_le_mul_of_nonneg_right _ (by positivity))
        push_cast
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith)
  by_cases h5 : b%3=2
  · simp only [if_pos h5] at h ⊢
    convert h using 1; ring
  · simp only [if_neg h5,sub_zero] at h ⊢
    convert h using 1; ring

end FreiMass
namespace FreiMass
open scoped BigOperators

theorem product_exponential (T : Finset ℕ) (v : ℕ → ℚ) (D : ℚ)
    (hv : ∀p∈T,0≤v p) (hd : D<128) (hs : ∑p∈T,v p ≤ D) :
    ∏ p∈T,(1+v p) ≤ ((1-D/128)⁻¹)^128 := by
  have hd' : (D:ℝ)<128 := by exact_mod_cast hd
  have hs' : ∑ p∈T, (v p:ℝ) ≤ (D:ℝ) := by exact_mod_cast hs
  have h := Finset.prod_le_prod (s := T)
    (f := fun p => 1+(v p:ℝ)) (g := fun p => Real.exp (v p))
    (fun p hp => by
      have h0 : (0:ℝ)≤v p := by exact_mod_cast hv p hp
      linarith)
    (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (v p:ℝ))
  rw [← Real.exp_sum] at h
  have hE := Real.add_one_le_exp (-((D:ℝ)/128))
  rw [Real.exp_neg] at hE
  have z : 0< -((D:ℝ)/128)+1 := by linarith
  rw [le_inv_comm₀ z (Real.exp_pos _)] at hE
  have upper : Real.exp (D:ℝ) ≤ ((1-(D:ℝ)/128)⁻¹)^128 := calc
    _ = Real.exp ((128:ℕ)*((D:ℝ)/128)) := by congr 1; push_cast; ring
    _ = _ := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by simpa [sub_eq_add_neg,add_comm] using hE) _
  exact_mod_cast h.trans ((Real.exp_le_exp.mpr hs').trans upper)

end FreiMass

namespace FreiMass
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1

theorem saturation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1+(1:ℚ)/(p^n.factorization p)))=2 := by
  have hp := prod_eq_two_mul hn
  have hn0 := hn.2.ne'
  have hd := Nat.prod_primeFactors_pow_factorization hn0
  have hprod : ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p) = 2*n := by exact_mod_cast hp
  have hden : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = n := by exact_mod_cast hd.symm
  have nonzero (p : ℕ) (h : p∈n.primeFactors) : (p:ℚ)^n.factorization p ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero)
  calc
    _ = ∏ p ∈ n.primeFactors, ((1+(p:ℚ)^n.factorization p)/((p:ℚ)^n.factorization p)) := by
      apply Finset.prod_congr rfl
      intro p h
      field_simp [nonzero p h]
      ring
    _ = _ := by
      rw [Finset.prod_div_distrib,hprod,hden]
      field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast hn0]

theorem shift_sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P S : Finset ℕ) (hP : ∀ p, p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ p∉S)
    (h1 : ∀ p∈P, n.factorization p=1) :
    (∀ q∈P, ∀ t, t.Prime → t≠2 → t∣q+1 → t∈S ∨ t∈P) ∧
    (∀ t∈P, ∀ x∈P, ∀ y∈P, t∣x+1 → t∣y+1 → x=y) := by
  let F (p : ℕ) := 1+p^n.factorization p
  have bal : ∏ p ∈ n.primeFactors, F p = 2*n := prod_eq_two_mul hn
  have f (p : ℕ) (h : p∈P) : F p=p+1 := by simp [F,h1 p h,Nat.add_comm]
  constructor
  · intro q hq t htp ht2 htd
    by_cases ht : t∈S
    · exact Or.inl ht
    apply Or.inr <| (hP t).2 ⟨?_,ht2,ht⟩
    have dv := Finset.dvd_prod_of_mem F ((hP q).1 hq).1
    rw [bal,f q hq] at dv
    have htn := (htp.dvd_mul.mp (htd.trans dv)).resolve_left (by
      intro hh
      have := Nat.le_of_dvd (by decide : 0<2) hh
      have := htp.two_le
      omega)
    exact Nat.mem_primeFactors.mpr ⟨htp,htn,hn.2.ne'⟩
  · intro t ht x hx y hy htx hty
    by_contra hxy
    have sub : ({x,y} : Finset ℕ) ⊆ n.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ((hP _).1 hx).1
      · exact ((hP _).1 hy).1
    have dv := Finset.prod_dvd_prod_of_subset _ _ F sub
    rw [bal,Finset.prod_pair hxy,f x hx,f y hy] at dv
    have dsq : t^2 ∣ 2*n := (show t^2 ∣ (x+1)*(y+1) by
      simpa only [pow_two] using Nat.mul_dvd_mul htx hty).trans dv
    have htp := Nat.prime_of_mem_primeFactors ((hP t).1 ht).1
    have cop : t.Coprime 2 := (Nat.coprime_primes htp Nat.prime_two).mpr ((hP t).1 ht).2.1
    have hd : t^2 ∣ n := (cop.pow_left 2).dvd_of_dvd_mul_left dsq
    have hg := (htp.pow_dvd_iff_le_factorization hn.2.ne').mp hd
    have := h1 t ht
    omega

end FreiMass



namespace FreiMass

def sixWeight (C : Finset ℕ) (p : ℕ) : ℚ :=
  if p=7 ∧ 13∈C then inv 7+geo 55 else
  if p=19 then inv 19+w 37 else
  if p=127 then inv 127+geo 1015 else w p

theorem six_le (C : Finset ℕ) (p : ℕ) : sixWeight C p ≤ w p := by
  unfold sixWeight
  split_ifs with h h19 h127
  · rw [h.1]; norm_num [inv,w,geo]
  · subst p; norm_num [inv,w,geo]
  · subst p; norm_num [inv,w,geo]
  · exact le_rfl

theorem six_inv (C : Finset ℕ) {p : ℕ} (hp : 2≤p) : inv p ≤ sixWeight C p := by
  unfold sixWeight
  split_ifs with h h19 h127
  · rw [h.1]; norm_num [inv,geo]
  · subst p; norm_num [inv,w,geo]
  · subst p; norm_num [inv,geo]
  · exact (weight_basic hp).1

theorem six_mono {C S : Finset ℕ} (sub : C⊆S) (q : ℕ) : sixWeight S q ≤ sixWeight C q := by
  by_cases h : q=7
  · subst q
    by_cases hC : 13∈C
    · simp [sixWeight,hC,sub hC]
    · simpa [sixWeight,hC] using six_le S 7
  · simp [sixWeight,h]

set_option maxRecDepth 4096 in
theorem six_edge (S : Finset ℕ) {a b d : ℕ} (ha : 2≤a) (hb : b.Prime)
    (out : b∉S) (hd : d%6=2) (eq : d*a=b+1) :
    inv a+sixWeight S b ≤ sixWeight S a := by
  have small := six_le S b
  have decay (c : ℕ) (hc : 2≤c) (cb : c≤b) : sixWeight S b ≤ geo c := by
    apply (small.trans (weight_basic hb.two_le).2).trans
    have t : (2:ℚ)≤c := by exact_mod_cast hc
    have h : (c:ℚ)≤b := by exact_mod_cast cb
    unfold geo
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  conv_rhs => unfold sixWeight
  split_ifs with h h19 h127
  · obtain ⟨rfl,mem⟩ := h
    have d2 : d≠2 := by
      rintro rfl
      have eq13 : b=13 := by omega
      exact out (eq13 ▸ mem)
    exact add_le_add_right (decay 55 (by decide) (by omega)) _
  · subst a
    by_cases d2 : d=2
    · have eq37 : b=37 := by omega
      exact add_le_add_right (eq37 ▸ small) _
    · have z := decay 151 (by decide) (by omega)
      apply add_le_add_right
      exact z.trans (by norm_num [geo,w])
  · subst a
    have d2 : d≠2 := by
      rintro rfl
      have b253 : b=253 := by omega
      exact (by norm_num : ¬Nat.Prime 253) (b253 ▸ hb)
    exact add_le_add_right (decay 1015 (by decide) (by omega)) _
  · exact (add_le_add_right small _).trans (weight_edge ha hb hd eq)

end FreiMass

namespace FreiMass
open Finset
def firstShift (b : ℕ) := (if b%3=2 then 4 else 2)*b
/-- A prime passes every fixed finite trial-divisor check. The listed divisors
suffice for the composites removed by the numerical intervals below. -/
def factorWitness (q : ℕ) : ℕ := (if q≤16999 then (if q≤3799 then (if q≤1333 then (if q≤559 then (if q≤259 then (if q≤145 then (if q≤91 then (if q≤49 then (if q≤25 then 5 else 7) else (if q≤85 then 5 else 7)) else (if q≤121 then (if q≤115 then 5 else 11) else (if q≤133 then 7 else 5))) else (if q≤205 then (if q≤175 then (if q≤169 then 13 else 5) else (if q≤187 then 11 else 5)) else (if q≤235 then (if q≤217 then 7 else 5) else (if q≤247 then 13 else 7)))) else (if q≤403 then (if q≤319 then (if q≤289 then (if q≤265 then 5 else 17) else (if q≤295 then 5 else 11)) else (if q≤355 then (if q≤343 then 7 else 5) else (if q≤391 then 17 else 13))) else (if q≤493 then (if q≤469 then (if q≤415 then 5 else 7) else (if q≤475 then 5 else 17)) else (if q≤517 then (if q≤505 then 5 else 11) else (if q≤529 then 23 else (if q≤535 then 5 else 13)))))) else (if q≤901 then (if q≤703 then (if q≤649 then (if q≤589 then (if q≤583 then 11 else 19) else (if q≤637 then 7 else 11)) else (if q≤679 then (if q≤655 then 5 else 7) else (if q≤685 then 5 else 19))) else (if q≤799 then (if q≤775 then (if q≤721 then 7 else 5) else (if q≤781 then 11 else 17)) else (if q≤847 then (if q≤835 then 5 else 7) else (if q≤871 then 13 else 17)))) else (if q≤1147 then (if q≤979 then (if q≤949 then (if q≤943 then 23 else 13) else (if q≤961 then 31 else 11)) else (if q≤1099 then (if q≤985 then 5 else 7) else (if q≤1135 then 5 else 31))) else (if q≤1183 then (if q≤1165 then (if q≤1159 then 19 else 5) else (if q≤1177 then 11 else 7)) else (if q≤1195 then (if q≤1189 then 29 else 5) else (if q≤1219 then 23 else (if q≤1273 then 19 else 31))))))) else (if q≤2449 then (if q≤1891 then (if q≤1615 then (if q≤1393 then (if q≤1363 then (if q≤1351 then 7 else 29) else (if q≤1375 then 5 else 7)) else (if q≤1507 then (if q≤1495 then 5 else 11) else (if q≤1561 then 7 else 5))) else (if q≤1819 then (if q≤1681 then (if q≤1639 then 11 else 41) else (if q≤1711 then 29 else 17)) else (if q≤1849 then (if q≤1825 then 5 else 43) else (if q≤1885 then 5 else 31)))) else (if q≤2155 then (if q≤2023 then (if q≤1921 then (if q≤1903 then 11 else 17) else (if q≤2005 then 5 else 7)) else (if q≤2107 then (if q≤2071 then 19 else 7) else (if q≤2119 then 13 else 5))) else (if q≤2335 then (if q≤2299 then (if q≤2209 then 47 else 11) else (if q≤2317 then 7 else 5)) else (if q≤2365 then (if q≤2359 then 7 else 5) else (if q≤2413 then 19 else (if q≤2419 then 41 else 31)))))) else (if q≤3103 then (if q≤2743 then (if q≤2575 then (if q≤2515 then (if q≤2479 then 37 else 5) else (if q≤2527 then 7 else 5)) else (if q≤2623 then (if q≤2599 then 23 else 43) else (if q≤2737 then 7 else 13))) else (if q≤2911 then (if q≤2839 then (if q≤2821 then 7 else 17) else (if q≤2899 then 13 else 41)) else (if q≤2989 then (if q≤2959 then 11 else 7) else (if q≤3007 then 31 else 29)))) else (if q≤3379 then (if q≤3211 then (if q≤3127 then (if q≤3115 then 5 else 53) else (if q≤3145 then 5 else 13)) else (if q≤3247 then (if q≤3223 then 11 else 17) else (if q≤3295 then 5 else 31))) else (if q≤3475 then (if q≤3409 then (if q≤3403 then 41 else 7) else (if q≤3439 then 19 else 5)) else (if q≤3595 then (if q≤3487 then 11 else 5) else (if q≤3679 then 13 else (if q≤3775 then 5 else 29)))))))) else (if q≤7819 then (if q≤5617 then (if q≤4699 then (if q≤4267 then (if q≤4135 then (if q≤4045 then (if q≤3871 then 7 else 5) else (if q≤4069 then 13 else 5)) else (if q≤4249 then (if q≤4147 then 11 else 7) else (if q≤4255 then 5 else 17))) else (if q≤4399 then (if q≤4369 then (if q≤4291 then 7 else 17) else (if q≤4393 then 23 else 53)) else (if q≤4465 then (if q≤4417 then 7 else 5) else (if q≤4543 then 7 else 37)))) else (if q≤5299 then (if q≤5053 then (if q≤4927 then (if q≤4879 then 7 else 13) else (if q≤4939 then 11 else 31)) else (if q≤5191 then (if q≤5095 then 5 else 29) else (if q≤5269 then 11 else 7))) else (if q≤5389 then (if q≤5335 then (if q≤5311 then 47 else 5) else (if q≤5371 then 41 else 17)) else (if q≤5473 then (if q≤5455 then 5 else 13) else (if q≤5575 then 5 else (if q≤5599 then 11 else 41)))))) else (if q≤6799 then (if q≤6439 then (if q≤5983 then (if q≤5719 then (if q≤5695 then 5 else 7) else (if q≤5899 then 17 else 31)) else (if q≤6187 then (if q≤6031 then 37 else 23) else (if q≤6391 then 7 else 47))) else (if q≤6559 then (if q≤6499 then (if q≤6463 then 23 else 67) else (if q≤6511 then 17 else 7)) else (if q≤6727 then (if q≤6595 then 5 else 7) else (if q≤6775 then 5 else 13)))) else (if q≤7435 then (if q≤7267 then (if q≤6859 then (if q≤6847 then 41 else 19) else (if q≤7105 then 5 else 13)) else (if q≤7303 then (if q≤7279 then 29 else 67) else (if q≤7399 then 7 else 5))) else (if q≤7513 then (if q≤7447 then (if q≤7441 then 7 else 11) else (if q≤7501 then 13 else 11)) else (if q≤7543 then (if q≤7519 then 73 else 19) else (if q≤7567 then 7 else (if q≤7615 then 5 else 7))))))) else (if q≤11599 then (if q≤9655 then (if q≤8359 then (if q≤8023 then (if q≤7903 then (if q≤7843 then 11 else 7) else (if q≤7999 then 19 else 71)) else (if q≤8119 then (if q≤8095 then 5 else 23) else (if q≤8227 then 19 else 13))) else (if q≤9247 then (if q≤8815 then (if q≤8479 then 61 else 5) else (if q≤9019 then 29 else 7)) else (if q≤9385 then (if q≤9271 then 73 else 5) else (if q≤9499 then 7 else 5)))) else (if q≤10471 then (if q≤10063 then (if q≤9799 then (if q≤9751 then 7 else 41) else (if q≤9919 then 7 else 29)) else (if q≤10207 then (if q≤10081 then 17 else 59) else (if q≤10339 then 7 else 37))) else (if q≤10975 then (if q≤10735 then (if q≤10579 then 71 else 5) else (if q≤10951 then 47 else 5)) else (if q≤10999 then (if q≤10981 then 79 else 17) else (if q≤11359 then 37 else (if q≤11407 then 11 else 7)))))) else (if q≤13717 then (if q≤12715 then (if q≤12121 then (if q≤11857 then (if q≤11659 then 89 else 71) else (if q≤11899 then 73 else 17)) else (if q≤12463 then (if q≤12319 then 97 else 11) else (if q≤12481 then 7 else 5))) else (if q≤13375 then (if q≤12955 then (if q≤12847 then 29 else 5) else (if q≤12991 then 11 else 5)) else (if q≤13519 then (if q≤13447 then 7 else 11) else (if q≤13615 then 5 else (if q≤13639 then 23 else 11))))) else (if q≤14959 then (if q≤14383 then (if q≤14167 then (if q≤14035 then 5 else 31) else (if q≤14287 then 7 else 19)) else (if q≤14761 then (if q≤14743 then 23 else 29) else (if q≤14857 then 83 else 7))) else (if q≤16279 then (if q≤15883 then (if q≤15775 then 5 else 7) else (if q≤16015 then 5 else 73)) else (if q≤16543 then (if q≤16399 then 23 else 71) else (if q≤16591 then 47 else (if q≤16795 then 5 else 89))))))))) else (if q≤59203 then (if q≤29545 then (if q≤22747 then (if q≤19651 then (if q≤18655 then (if q≤17671 then (if q≤17479 then (if q≤17071 then 43 else 7) else (if q≤17575 then 5 else 41)) else (if q≤18031 then (if q≤17935 then 5 else 13) else (if q≤18391 then 53 else 5))) else (if q≤19117 then (if q≤18847 then (if q≤18799 then 11 else 47) else (if q≤19039 then 79 else 7)) else (if q≤19519 then (if q≤19135 then 5 else 131) else (if q≤19645 then 5 else 43)))) else (if q≤21199 then (if q≤20383 then (if q≤20215 then (if q≤19999 then 7 else 5) else (if q≤20239 then 37 else 11)) else (if q≤20767 then (if q≤20671 then 7 else 19) else (if q≤21079 then 107 else 17))) else (if q≤21691 then (if q≤21343 then (if q≤21295 then 5 else 7) else (if q≤21583 then 113 else 109)) else (if q≤21895 then (if q≤21823 then 139 else 5) else (if q≤22471 then 23 else (if q≤22735 then 5 else 23)))))) else (if q≤25567 then (if q≤23407 then (if q≤23119 then (if q≤22879 then (if q≤22813 then 7 else 137) else (if q≤22999 then 109 else 61)) else (if q≤23323 then (if q≤23275 then 5 else 83) else (if q≤23359 then 7 else 89))) else (if q≤24751 then (if q≤24271 then (if q≤24127 then 23 else 13) else (if q≤24661 then 7 else 53)) else (if q≤25231 then (if q≤24991 then 67 else 23) else (if q≤25519 then 13 else 37)))) else (if q≤27199 then (if q≤26383 then (if q≤25687 then (if q≤25651 then 113 else 17) else (if q≤25915 then 5 else 7)) else (if q≤26587 then (if q≤26485 then 5 else 11) else (if q≤26911 then 17 else 59))) else (if q≤28831 then (if q≤28423 then (if q≤27439 then 23 else 43) else (if q≤28555 then 5 else 11)) else (if q≤29119 then (if q≤29071 then 7 else 37) else (if q≤29215 then 5 else (if q≤29281 then 7 else 5))))))) else (if q≤40327 then (if q≤35359 then (if q≤30799 then (if q≤29791 then (if q≤29743 then (if q≤29677 then 59 else 7) else (if q≤29767 then 17 else 31)) else (if q≤30175 then (if q≤30007 then 37 else 5) else (if q≤30751 then 7 else 19))) else (if q≤33727 then (if q≤32185 then (if q≤31279 then 31 else 5) else (if q≤33523 then 7 else 29)) else (if q≤35155 then (if q≤34363 then 7 else 5) else (if q≤35263 then 179 else 19)))) else (if q≤37855 then (if q≤36175 then (if q≤35971 then (if q≤35377 then 17 else 13) else (if q≤36079 then 109 else 5)) else (if q≤37267 then (if q≤36799 then 7 else 83) else (if q≤37543 then 11 else 5))) else (if q≤38623 then (if q≤38455 then (if q≤37999 then 13 else 5) else (if q≤38479 then 7 else 13)) else (if q≤39007 then (if q≤38719 then 31 else 19) else (if q≤39643 then 29 else (if q≤40255 then 5 else 7)))))) else (if q≤50335 then (if q≤43927 then (if q≤42319 then (if q≤41359 then (if q≤40963 then 13 else 59) else (if q≤41875 then 5 else 101)) else (if q≤43471 then (if q≤42559 then 11 else 29) else (if q≤43807 then 71 else 13))) else (if q≤45967 then (if q≤44527 then (if q≤43999 then 23 else 7) else (if q≤45151 then 163 else 43)) else (if q≤47839 then (if q≤47395 then 5 else 11) else (if q≤48031 then 43 else (if q≤48667 then 41 else 5))))) else (if q≤54463 then (if q≤52135 then (if q≤51391 then (if q≤50863 then 19 else 17) else (if q≤51823 then 29 else 5)) else (if q≤53311 then (if q≤53107 then 23 else 89) else (if q≤54079 then 41 else 107))) else (if q≤56143 then (if q≤55615 then (if q≤54871 then 37 else 5) else (if q≤55999 then 29 else 23)) else (if q≤57187 then (if q≤57151 then 67 else 13) else (if q≤58975 then 5 else (if q≤59047 then 137 else 73)))))))) else (if q≤140623 then (if q≤90943 then (if q≤69919 then (if q≤66043 then (if q≤61267 then (if q≤59839 then (if q≤59431 then 103 else 13) else (if q≤60367 then 17 else 197)) else (if q≤64447 then (if q≤63535 then 5 else 17) else (if q≤64735 then 5 else 211))) else (if q≤68287 then (if q≤67183 then (if q≤66367 then 7 else 23) else (if q≤67999 then 53 else 23)) else (if q≤68671 then (if q≤68551 then 7 else 43) else (if q≤68815 then 5 else 29)))) else (if q≤75199 then (if q≤72127 then (if q≤71455 then (if q≤70303 then 229 else 5) else (if q≤71743 then 7 else 11)) else (if q≤73963 then (if q≤73567 then 13 else 37) else (if q≤74935 then 5 else 139))) else (if q≤84799 then (if q≤79375 then (if q≤77791 then 7 else 5) else (if q≤80959 then 19 else 11)) else (if q≤85951 then (if q≤85183 then 7 else 23) else (if q≤86335 then 5 else (if q≤89887 then 7 else 199)))))) else (if q≤111391 then (if q≤98647 then (if q≤93295 then (if q≤91255 then (if q≤90991 then 19 else 5) else (if q≤91999 then 197 else 5)) else (if q≤97087 then (if q≤93631 then 109 else 17) else (if q≤98191 then 149 else 23))) else (if q≤105535 then (if q≤102751 then (if q≤99007 then 181 else 11) else (if q≤103999 then 7 else 5)) else (if q≤109759 then (if q≤106351 then 7 else 13) else (if q≤111295 then 5 else 7)))) else (if q≤119071 then (if q≤116287 then (if q≤114223 then (if q≤113695 then 5 else 17) else (if q≤115519 then 331 else 103)) else (if q≤118711 then (if q≤118183 then 13 else 17) else (if q≤118975 then 5 else 23))) else (if q≤125503 then (if q≤122671 then (if q≤120031 then 29 else 61) else (if q≤123199 then 17 else 7)) else (if q≤131647 then (if q≤128743 then 31 else 47) else (if q≤132847 then 11 else (if q≤137455 then 5 else 7))))))) else (if q≤237727 then (if q≤169135 then (if q≤153823 then (if q≤148015 then (if q≤144319 then (if q≤143887 then 19 else 7) else (if q≤144703 then 13 else 5)) else (if q≤150175 then (if q≤149071 then 13 else 5) else (if q≤151999 then 97 else 101))) else (if q≤161311 then (if q≤157759 then (if q≤153919 then 19 else 7) else (if q≤158575 then 5 else 97)) else (if q≤165439 then (if q≤163855 then 5 else 23) else (if q≤167503 then 7 else 5)))) else (if q≤190399 then (if q≤176527 then (if q≤173887 then (if q≤169279 then 11 else 7) else (if q≤175711 then 29 else 13)) else (if q≤186559 then (if q≤178111 then 277 else 197) else (if q≤189727 then 23 else 11))) else (if q≤212431 then (if q≤207295 then (if q≤199711 then 41 else 5) else (if q≤208543 then 107 else 79)) else (if q≤224575 then (if q≤219487 then 17 else 5) else (if q≤236191 then 251 else (if q≤236815 then 5 else 7)))))) else (if q≤468511 then (if q≤314335 then (if q≤274207 then (if q≤254143 then (if q≤241471 then 19 else 79) else (if q≤268735 then 5 else 37)) else (if q≤305887 then (if q≤295855 then 5 else 499) else (if q≤306127 then 107 else 5))) else (if q≤394591 then (if q≤365023 then (if q≤314431 then 13 else 29) else (if q≤372415 then 5 else 197)) else (if q≤423775 then (if q≤410431 then 7 else 5) else (if q≤425407 then 173 else (if q≤456895 then 5 else 257))))) else (if q≤592063 then (if q≤531391 then (if q≤490687 then (if q≤472735 then 5 else 541) else (if q≤514975 then 5 else 7)) else (if q≤549823 then (if q≤536383 then 23 else 487) else (if q≤562495 then 5 else 53))) else (if q≤670015 then (if q≤634303 then (if q≤596287 then 401 else 89) else (if q≤655423 then 163 else 5)) else (if q≤758335 then (if q≤706111 then 7 else 5) else (if q≤980287 then 7 else (if q≤1056703 then 17 else 43))))))))))

def lowRoots (b : ℕ) (C : Finset ℕ) : Finset ℕ :=
  ((Finset.range 3).image (fun i => firstShift b*4^i-1)).filter
    (fun q => 2≤q ∧ (2≤factorWitness q → factorWitness q<q → ¬factorWitness q∣q) ∧ q∉C)
def fiberCap (b : ℕ) (C : Finset ℕ) : ℚ :=
  (∑ q∈lowRoots b C, sixWeight C q) + (2/((64*(firstShift b):ℕ)- (2:ℚ)))*(4/3)
def discount (b : ℕ) (C : Finset ℕ) : ℚ := max 0 ((5/3:ℚ)*(1/b)-fiberCap b C)

private theorem root_form {q b : ℕ} (pr : q.Prime) (hr : q%3=1) (part : oddpart q=b) :
    ∃ i : ℕ, q+1=firstShift b*4^i := by
  obtain ⟨a,ha,he⟩ := powers pr hr
  rw [part] at he
  let i := (a-1)/2
  refine ⟨i,?_⟩
  have hcase : a=1+2*i ∨ a=2+2*i := by dsimp [i]; omega
  have four : 4^i%3=1 := by rw [Nat.pow_mod]; norm_num
  rcases hcase with h|h
  · have eq : q+1=2*b*4^i := by rw [he,h,pow_add,pow_mul]; ring
    have m := congrArg (fun x : ℕ => x%3) eq
    change (q+1)%3=(2*b*4^i)%3 at m
    rw [Nat.mul_mod, four, mul_one, Nat.mod_mod, Nat.mul_mod] at m
    have nb : b%3≠2 := by intro e; rw [e] at m; omega
    simpa only [firstShift,if_neg nb] using eq
  · have eq : q+1=4*b*4^i := by rw [he,h,pow_add,pow_mul]; ring
    have m := congrArg (fun x : ℕ => x%3) eq
    change (q+1)%3=(4*b*4^i)%3 at m
    rw [Nat.mul_mod,four,mul_one,Nat.mod_mod,Nat.mul_mod] at m
    have hb : b%3=2 := by norm_num at m; omega
    simpa only [firstShift,if_pos hb] using eq

theorem refined_fiber (T C : Finset ℕ) {b : ℕ} (hb : 5≤b)
    (ht : ∀ q∈T, q.Prime ∧ q%3=1 ∧ oddpart q=b ∧ q∉C) :
    ∑q∈T,sixWeight C q ≤ (5/3:ℚ)*(1/b)-discount b C := by
  classical
  have gen := mixed_fiber T hb (fun q h => ⟨(ht q h).1,(ht q h).2.1,(ht q h).2.2.1⟩)
  have basic : ∑q∈T,w q ≤ (5/3:ℚ)*(1/b) := by split at gen <;> exact gen.trans (sub_le_self _ (by positivity))
  have high : ∑q∈T \ lowRoots b C,w q ≤ (2/((64*(firstShift b):ℕ)-(2:ℚ)))*(4/3) := by
    have lower : 2<64*firstShift b := by unfold firstShift; split <;> omega
    apply geometric _ (fun j => 64*firstShift b*4^j-1) _ (by
      have : (2:ℚ)<(64*firstShift b:ℕ) := by exact_mod_cast lower
      positivity)
    intro q hq
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨pr,hr,part,abs⟩ := ht q h1
    obtain ⟨i,hi⟩ := root_form pr hr part
    have big : 3 ≤ i := by
      by_contra! sm
      apply h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr sm,by omega⟩,pr.two_le,(Nat.prime_def_lt'.mp pr).2 (factorWitness q),abs⟩
    have eq : q+1=64*firstShift b*4^(i-3) := by
      conv_lhs => rw [hi,show i=3+(i-3) by omega,pow_add]
      ring
    exact ⟨i-3,by omega,envelope pr lower eq.ge⟩
  have sub : ∑q∈T ∩ lowRoots b C,sixWeight C q ≤ ∑q∈lowRoots b C,sixWeight C q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    intro q h _
    have two := (Finset.mem_filter.mp h).2.1
    have h := six_inv C two
    exact (by unfold inv; positivity : 0≤ inv q).trans h
  have mono (Q : Finset ℕ) : ∑q∈Q,sixWeight C q ≤ ∑q∈Q,w q :=
    Finset.sum_le_sum (fun q _=>six_le C q)
  have basic' := (mono T).trans basic
  have high' := (mono (T \ lowRoots b C)).trans high
  have both := Finset.sum_inter_add_sum_sdiff T (lowRoots b C) (sixWeight C)
  unfold discount fiberCap
  rcases le_total (5/3*(1/(b:ℚ))-((∑q∈lowRoots b C,sixWeight C q)+(2/((64*firstShift b:ℕ)-(2:ℚ)))*(4/3))) 0 with h|h
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h]; linarith
set_option maxRecDepth 4096 in
theorem deep_pure_tail (T : Finset ℕ)
    (ht : ∀ q∈T, q.Prime ∧ q%3=1 ∧ oddpart q=1 ∧ q≠7 ∧ q≠31 ∧ q≠127) :
    ∑ q∈T,w q ≤ 8/24570 := by
  have h := geometric T (fun i=>8192*4^i-1) (2/8190) (by norm_num) (by
    intro q hq
    obtain ⟨hp,hr,hb,h7,h31,h127⟩ := ht q hq
    obtain ⟨a,ha,he⟩ := powers hp hr
    rw [hb,mul_one] at he
    have hpar : a%2=1 := by
      by_contra! hh
      have hh' : a=2*(a/2) := by omega
      have hm := congrArg (fun v : ℕ => v%3) he
      change (q+1)%3=2^a%3 at hm
      rw [hh',pow_mul,Nat.pow_mod] at hm
      norm_num at hm
      omega
    have hmin : 13≤a := by
      have hp2 := hp.two_le
      have n511 : q≠511 := by rintro rfl; exact (by norm_num : ¬Nat.Prime 511) hp
      have n2047 : q≠2047 := by rintro rfl; exact (by norm_num : ¬Nat.Prime 2047) hp
      by_contra! h
      interval_cases a <;> norm_num at he ha hpar <;> omega
    let i := (a-13)/2
    have hi : a=13+2*i := by dsimp [i]; omega
    have sq : q+1=8192*4^i := by rw [he,hi,pow_add,pow_mul]; norm_num
    refine ⟨i,by simp [←sq],?_⟩
    convert envelope hp (show 2<8192 by decide) sq.ge using 1
    norm_num)
  linarith

end FreiMass

namespace FreiMass
open Finset

def pureCap (C : Finset ℕ) : ℚ :=
  (if 7∈C then 0 else sixWeight C 7)+(if 31∈C then 0 else sixWeight C 31)+sixWeight C 127+8/24570

theorem six_root_cap (R A C F : Finset ℕ)
    (hr : ∀q∈R,q.Prime ∧ q%3=1 ∧ q∉C) (ha : ∀p∈A,p.Prime ∧ 5≤p)
    (supp : ∀q∈R,∀p,p.Prime → p∣oddpart q → p∈A)
    (hF : ∀b∈F, 5≤b ∧ b.primeFactors⊆A) :
    ∑q∈R,sixWeight C q ≤ pureCap C+(5/3)*(euler A-1)-∑b∈F,discount b C := by
  classical
  let V := R.filter (fun q => oddpart q=1)
  let U := R.filter (fun q => oddpart q≠1)
  let B := U.image oddpart ∪ F
  have large (b : ℕ) (hb : b∈B) : 5≤b := by
    rcases Finset.mem_union.mp hb with h|h
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hq
      have dv := Nat.minFac_dvd (oddpart q)
      exact (ha _ (supp q hm _ (Nat.minFac_prime hn) dv)).2.trans
        (Nat.le_of_dvd (Nat.ordCompl_pos 2 (Nat.succ_ne_zero q)) dv)
    · exact (hF b h).1
  have total := nonunit_recip B A (fun p hp => (ha p hp).1) (by
    intro b hb p hp hd
    rcases Finset.mem_union.mp hb with h|h
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact supp q (Finset.mem_filter.mp hq).1 p hp hd
    · exact (hF b h).2 (Nat.mem_primeFactors.mpr ⟨hp,hd,by have := (hF b h).1; omega⟩)) (by
    intro h; have := large 1 h; omega)
  have mixed : ∑q∈U,sixWeight C q ≤ (5/3)*(euler A-1)-∑b∈F,discount b C := calc
    _ = ∑b∈B, ∑q∈U.filter (fun q=>oddpart q=b),sixWeight C q :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hh => Finset.mem_union_left _ (Finset.mem_image_of_mem oddpart hh)) (sixWeight C)).symm
    _ ≤ ∑b∈B, ((5/3:ℚ)*(1/b)-discount b C) := by
      apply Finset.sum_le_sum
      intro b hb
      apply refined_fiber _ _ (large b hb)
      intro q hq
      obtain ⟨h,part⟩ := Finset.mem_filter.mp hq
      obtain ⟨pr,hr',abs⟩ := hr q (Finset.mem_filter.mp h).1
      exact ⟨pr,hr',part,abs⟩
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib,←Finset.mul_sum]
      have bigger := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun b=>discount b C)
        (show F⊆B from Finset.subset_union_right) (by intro b _ _; exact le_max_left _ _)
      linarith
  have tail := deep_pure_tail (((V.erase 7).erase 31).erase 127) (by
    intro q hq
    obtain ⟨h127,hm⟩ := Finset.mem_erase.mp hq
    obtain ⟨h31,hm⟩ := Finset.mem_erase.mp hm
    obtain ⟨h7,hm⟩ := Finset.mem_erase.mp hm
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
    exact ⟨(hr q hm).1,(hr q hm).2.1,he,h7,h31,h127⟩)
  have tail' := (Finset.sum_le_sum (s:=(((V.erase 7).erase 31).erase 127))
    (fun q _=>six_le C q)).trans tail
  have toss (T : Finset ℕ) (p : ℕ) (pr : p.Prime) (hh : ∀q∈T,q∉C) :
      ∑q∈T,sixWeight C q ≤ (if p∈C then 0 else sixWeight C p)+∑q∈T.erase p,sixWeight C q := by
    by_cases h : p∈T
    · rw [if_neg (hh p h),Finset.add_sum_erase _ _ h]
    · rw [Finset.erase_eq_of_notMem h]
      have nn := (by unfold inv; positivity : 0≤ inv p).trans (six_inv C pr.two_le)
      split <;> linarith
  have tv (q : ℕ) (hq : q∈V) := (hr q (Finset.mem_filter.mp hq).1).2.2
  have s7 := toss V 7 (by decide) tv
  have s31 := toss (V.erase 7) 31 (by decide) (fun q hq => tv q (Finset.mem_erase.mp hq).2)
  have s127 := toss ((V.erase 7).erase 31) 127 (by decide)
    (fun q hq=> tv q (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2)
  have w127 : 0≤ sixWeight C 127 := (by norm_num [inv] : 0≤ inv 127).trans (six_inv C (by decide))
  have cap127 : (if 127∈C then (0:ℚ) else sixWeight C 127) ≤ sixWeight C 127 := by split <;> linarith
  have split := Finset.sum_filter_add_sum_filter_not R (fun q=>oddpart q=1) (sixWeight C)
  change (∑q∈V,sixWeight C q)+(∑q∈U,sixWeight C q)=_ at split
  unfold pureCap
  linarith

theorem six_forest (P S : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p%3=1)
    (dis : ∀p∈P,p∉S)
    (hdiv : ∀ p∈P, ∀ q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈S ∨ q∈P)
    (hunique : ∀ r∈P, ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q) :
    ∃R⊆P, (∑p∈P,inv p) ≤ ∑q∈R,sixWeight S q ∧ ∀q∈R,∀p,p.Prime → p∣oddpart q → p∈S := by
  classical
  let g : ℕ → ℕ := fun p => if h : ∃ r∈P, r∣p+1 then Classical.choose h else 0
  have gs (p : ℕ) (h : ∃ r∈P, r∣p+1) : g p∈P ∧ g p∣p+1 := by
    simpa only [g,dif_pos h] using Classical.choose_spec h
  have gd (p : ℕ) (hg : g p∈P) : g p∣p+1 := by
    by_cases h : ∃ r∈P, r∣p+1
    · exact (gs p h).2
    · have h0 : 0∈P := by simpa [g,h] using hg
      exact (Nat.not_prime_zero (hP 0 h0).1).elim
  have pp (p : ℕ) (hp : p∈P) : p≠2 := by
    have := (hP p hp).2
    omega
  have step : (∑ p ∈ P, inv p) ≤ ∑ p ∈ P.filter (fun p => g p ∉ P), sixWeight S p := by
    apply root_bound P g inv (sixWeight S)
    · intro p hp q hq hgp he
      exact hunique (g p) hgp p hp q hq (gd p hgp) (he.symm ▸ gd q (he ▸ hgp))
    · intro p hp
      exact six_inv S (hP p hp).1.two_le
    · intro p hp hgp
      obtain ⟨d,hd⟩ := gd p hgp
      have hpr := (hP p hp).1
      have hgr := (hP (g p) hgp).1
      have hm : p%3=1 := (hP p hp).2
      have hgm : (g p)%3=1 := (hP (g p) hgp).2
      have h2p := Nat.odd_iff.mp (hpr.odd_of_ne_two (pp p hp))
      have h2g := Nat.odd_iff.mp (hgr.odd_of_ne_two (pp (g p) hgp))
      have m2 := congrArg (fun n : ℕ => n%2) hd
      have m3 := congrArg (fun n : ℕ => n%3) hd
      change (p+1)%2 = (g p*d)%2 at m2
      change (p+1)%3 = (g p*d)%3 at m3
      rw [Nat.mul_mod,h2g,one_mul,Nat.mod_mod] at m2
      rw [Nat.mul_mod,hgm,one_mul,Nat.mod_mod] at m3
      have h6 : d%6=2 := by omega
      apply six_edge S hgr.two_le hpr (dis p hp) h6
      exact (Nat.mul_comm d (g p)).trans hd.symm
  refine ⟨_,Finset.filter_subset _ _,step,?_⟩
  intro q hq p hp hd
  obtain ⟨hm,hout⟩ := Finset.mem_filter.mp hq
  have hn : p≠2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q) hd
  have dv := hd.trans (Nat.ordCompl_dvd (q+1) 2)
  exact (hdiv q hm p hp hn dv).resolve_right fun h => hout (gs q ⟨p,h,dv⟩).1


end FreiMass

namespace FreiMass
open Finset

end FreiMass
namespace FreiLabels
open OMA.R_Erdos1052_erdos_1052_R1

theorem periodic_factor (p t e d : ℕ) (he : e%(2*t)=t)
    (hd : d ∣ (1+p^t)) : d ∣ (1+p^e) := by
  have repr : e=t*(2*(e/(2*t))+1) := by
    have h := Nat.mod_add_div e (2*t)
    rw [he] at h
    nlinarith
  have odd : Odd (2*(e/(2*t))+1) := ⟨e/(2*t),rfl⟩
  have h : p^t+1 ∣ (p^t)^(2*(e/(2*t))+1)+1 := by
    simpa using (odd.nat_add_dvd_pow_add_pow (x:=p^t) (y:=1))
  rw [repr,pow_mul,Nat.add_comm]
  exact (by simpa [Nat.add_comm] using hd : d ∣ p^t+1).trans h

def hits (n r : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun q=>q≠2 ∧ n.factorization q=1 ∧ r∣q+1)

/-- Every copy spent by the designated component removes one available simple incidence. -/
theorem incidence_balance {n r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime)
    (hne : r≠2) (hs : s∈n.primeFactors) (hns : s∉hits n r) :
    (hits n r).card+(1+s^n.factorization s).factorization r ≤ n.factorization r := by
  classical
  let F (q : ℕ) := 1+q^n.factorization q
  let v (q : ℕ) := (F q).factorization r
  have eq : ∑ q∈n.primeFactors,v q = n.factorization r := by
    have h := congrArg (fun m : ℕ=>m.factorization r) (prod_eq_two_mul hn)
    change (∏ q∈n.primeFactors,F q).factorization r=(2*n).factorization r at h
    have hnd : ¬r∣2 := by
      intro h
      exact hne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    rw [Nat.factorization_prod (fun q _=> by dsimp [F]; positivity),Finsupp.finsetSum_apply,
      Nat.factorization_mul two_ne_zero hn.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd,zero_add] at h
    exact h
  have count : (hits n r).card ≤ ∑q∈hits n r,v q := by
    calc
      _ = ∑_q∈hits n r,1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨_,_,one,dvd⟩ := Finset.mem_filter.mp hq
        apply pr.factorization_pos_of_dvd (by dsimp [F]; positivity)
        simpa [F,one,Nat.add_comm] using dvd
  have sub : insert s (hits n r) ⊆ n.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact hs
    · exact (Finset.mem_filter.mp h).1
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f:=v) sub (by intros; omega)
  rw [Finset.sum_insert hns,eq] at bound
  change (hits n r).card+v s ≤ _
  omega

end FreiLabels
namespace FreiMass
def repeatCost (p : ℕ) : ℚ := (1:ℚ)/(p:ℚ)^2

theorem six_evidence (n : ℕ) (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬3∣n) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ha : 20≤padicValNat 2 n) :
    ∃ (R : Finset ℕ), (∀q∈R,q.Prime ∧ q%3=1 ∧ q∉S ∧ q∈n.primeFactors ∧ n.factorization q=1 ∧ q≠2) ∧
    (∀q∈R,∀p,p.Prime → p∣oddpart q → p∈S) ∧
    69/100 < (∑q∈R,sixWeight S q)+∑p∈S,(1:ℚ)/(p:ℚ)^n.factorization p := by
  classical
  have large (p : ℕ) (hp : p∈S) : p.Prime ∧ 5≤p := by
    obtain ⟨pr,ne,hd⟩ := (hS p).1 hp
    have hne : p≠3 := by rintro rfl; exact h3 ((dvd_pow_self 3 (by decide : 2≠0)).trans hd)
    refine ⟨pr,?_⟩
    by_contra! hh; interval_cases p <;> norm_num at *
  have branch := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_none hn hS h3
  let O := n.primeFactors.erase 2
  let P := O \ S
  let v (p : ℕ) := (1:ℚ)/((p:ℚ)^n.factorization p)
  have subS : S ⊆ O := by
    intro p hp
    obtain ⟨pr,ne,sq⟩ := (hS p).1 hp
    exact Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩⟩
  have pos (p : ℕ) (hp : p∈n.primeFactors) : 0<n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hP (p : ℕ) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ p∉S := by
    simp [P,O, and_left_comm, and_assoc, and_comm]
  have one (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    obtain ⟨hm,hs⟩ := Finset.mem_sdiff.mp hp
    have := pos p (Finset.mem_erase.mp hm).2
    have pr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hm).2
    have h : ¬2≤n.factorization p := fun he => hs ((hS p).2
      ⟨pr,(Finset.mem_erase.mp hm).1,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
    omega
  have good (p : ℕ) (hp : p∈P) : p.Prime ∧ p%3=1 := by
    obtain ⟨hm',hne,_⟩ := (hP p).1 hp
    exact ⟨Nat.prime_of_mem_primeFactors hm',branch.2.2.1 p hm' hne (one p hp)⟩
  obtain ⟨divs,unique⟩ := shift_sources hn P S hP one
  obtain ⟨R,subR,hpaths,hdivs⟩ := six_forest P S good (fun p hp=>((hP p).1 hp).2.2) divs unique
  refine ⟨R,(fun q hq=>⟨(good q (subR hq)).1,(good q (subR hq)).2,((hP q).1 (subR hq)).2.2,((hP q).1 (subR hq)).1,one q (subR hq),((hP q).1 (subR hq)).2.1⟩),hdivs,?_⟩
  have split := Finset.sum_sdiff subS (f:=v)
  change (∑p∈P,v p)+(∑p∈S,v p)=∑p∈O,v p at split
  have simple' : (∑p∈P,v p) = ∑p∈P,(1:ℚ)/p := Finset.sum_congr rfl (fun p hp => by simp [v,one p hp])
  have mass : ∑p∈O,v p ≤ (∑q∈R,sixWeight S q)+∑p∈S,(1:ℚ)/(p:ℚ)^n.factorization p := by
    change ∑p∈O,v p ≤ (∑q∈R,sixWeight S q)+∑p∈S,v p
    rw [simple'] at split
    change (∑p∈P,(1:ℚ)/p) ≤ ∑q∈R,sixWeight S q at hpaths
    linarith
  have ha' : 20 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  have h2 : 2∈n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have eq := saturation hn
  change (∏p∈n.primeFactors, (1+v p))=2 at eq
  rw [← Finset.mul_prod_erase _ _ h2] at eq
  change (1+v 2)*(∏p∈O,(1+v p))=2 at eq
  have d2 : (2:ℚ)^20 ≤ (2:ℚ)^n.factorization 2 := pow_le_pow_right₀ (by norm_num) (by omega)
  have top : 1+v 2 ≤ 1+1/(2:ℚ)^20 := by
    apply add_le_add_right
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) d2
  have impossible (D : ℚ) (hd : D<128) (hd' : ∑p∈O,v p ≤ D)
      (hh : (1+1/(2:ℚ)^20)*((1-D/128)⁻¹)^128 < 2) : False := by
    have h := product_exponential O v D (fun _ _ => by dsimp [v]; positivity) hd hd'
    have b := mul_le_mul top h (Finset.prod_nonneg (fun _ _ => by dsimp [v]; positivity)) (by norm_num)
    rw [eq] at b
    exact (not_lt_of_ge b) hh
  by_contra! small
  exact impossible (69/100) (by norm_num) (mass.trans small) (by norm_num)


end FreiMass

namespace FreiMass
open Finset

def numericCap (C F : Finset ℕ) (t k : ℕ) : ℚ :=
  pureCap C+(5/3)*(euler (C)*((t:ℚ)/(t-1))^k-1)
  - (∑b∈F,discount b C)+(∑p∈C,repeatCost p)+(k:ℚ)/(t:ℚ)^2

structure BoxData (S : Finset ℕ) (limit : ℕ) (cut : ℚ) : Prop where
  large : ∀p∈S,p.Prime ∧ 5≤p
  card : S.card=limit
  evidence : ∃R : Finset ℕ, (∀q∈R,q.Prime ∧ q%3=1 ∧ q∉S) ∧
    (∀q∈R,∀p,p.Prime → p∣oddpart q → p∈S) ∧
    cut < (∑q∈R,sixWeight S q)+∑p∈S,repeatCost p

theorem six_box {S C F : Finset ℕ} {limit : ℕ} {cut : ℚ} {t k low : ℕ}
    (h : BoxData S limit cut) (sz : C.card+k=limit) (ht : 2≤t)
    (smooth : ∀b∈F,5≤b ∧ b.primeFactors⊆C)
    (num : numericCap C F t k ≤ cut) (sub : C⊆S)
    (lower : ∀r∈S \ C,low≤r) :
    ∃p : ℕ, p<t ∧ low≤p ∧ p.Prime ∧ p∉C ∧ insert p C⊆S ∧
      ∀r∈S \ insert p C,p+1≤r := by
  classical
  let T := S \ C
  have tk : T.card=k := by rw [Finset.card_sdiff_of_subset sub,h.card]; omega
  have ac : C ⊆ S := sub
  have haveSmall : ∃p∈T,p<t := by
    by_contra! tall
    obtain ⟨R,hr,hs,mass⟩ := h.evidence
    have upper := six_root_cap R (S) C F (fun q hq=>⟨(hr q hq).1,(hr q hq).2.1,fun hc=>(hr q hq).2.2 (sub hc)⟩)
      h.large hs
      (fun b hb=>⟨(smooth b hb).1,Finset.Subset.trans (smooth b hb).2 ac⟩)
    have mono := Finset.sum_le_sum (s:=R) (fun q _=>six_mono sub q)
    have upper' := mono.trans upper
    have diff : S \ C = T := rfl
    have prod := Finset.prod_sdiff ac (f:=fun p : ℕ => (p:ℚ)/(p-1))
    rw [diff] at prod
    change euler T*euler (C)=euler (S) at prod
    have t' : (2:ℚ)≤t := by exact_mod_cast ht
    have tailE : euler T ≤ ((t:ℚ)/(t-1))^k := by
      rw [←tk]
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · intro p hp
        have p' : (2:ℚ)≤p := by exact_mod_cast (ht.trans (tall p hp))
        exact div_nonneg (by positivity) (by linarith)
      · intro p hp
        have p' : (t:ℚ)≤p := by exact_mod_cast tall p hp
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    have posE : 0≤euler (C) := by
      apply Finset.prod_nonneg
      intro p hp
      have hh := ac hp
      have ps : p∈S := hh
      have p' : (5:ℚ)≤p := by exact_mod_cast (h.large p ps).2
      exact div_nonneg (by positivity) (by linarith)
    have product := mul_le_mul_of_nonneg_left tailE posE
    rw [mul_comm _ (euler (C))] at prod
    have repeatSplit := Finset.sum_sdiff sub (f:=repeatCost)
    have repeats : ∑p∈T,repeatCost p ≤ (k:ℚ)/(t:ℚ)^2 := calc
      _ ≤ ∑_p∈T,(1:ℚ)/(t:ℚ)^2 := by
        apply Finset.sum_le_sum
        intro p hp
        have p' : (t:ℚ)≤p := by exact_mod_cast tall p hp
        unfold repeatCost
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ = _ := by simp [tk]; ring
    change (∑p∈T,repeatCost p)+_= _ at repeatSplit
    unfold numericCap at num
    linarith
  obtain ⟨q,hq,qsmall⟩ := haveSmall
  let p := T.min' ⟨q,hq⟩
  have pm : p∈T := Finset.min'_mem _ _
  have least : ∀r∈T,p≤r := fun r hr=>Finset.min'_le _ r hr
  refine ⟨p,(least q hq).trans_lt qsmall,lower p pm,(h.large p (Finset.mem_sdiff.mp pm).1).1,
    (Finset.mem_sdiff.mp pm).2,Finset.insert_subset (Finset.mem_sdiff.mp pm).1 sub,?_⟩
  intro r hr
  obtain ⟨rs,rc⟩ := Finset.mem_sdiff.mp hr
  have nt : r≠p ∧ r∉C := by simpa only [Finset.mem_insert,not_or] using rc
  have le := least r (Finset.mem_sdiff.mpr ⟨rs,nt.2⟩)
  omega
end FreiMass



/-! The finite interval cover for six repeated odd primes. -/
namespace FreiMass
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_13_17_19_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,19,23}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_11_13_17 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 17 (insert 13 (insert 11 (insert 7 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 11 (insert 7 (∅:Finset ℕ))))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,13,17,77,119}) (t:=18) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_11_17_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,17,19,49,77,119,121,133,187,209,289,323,343,361,539,833,847,931,1309,1331,1463,2023,2057,2261,2299,2527}) (t:=20) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_11_19_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 19 (insert 11 (insert 7 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 11 (insert 7 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,19,23}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_13_17_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,19,121,143,169,187,209,221,247,323,361}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 24, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact absent_11_13_17_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_13_17_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,23}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_13_19_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 13 (insert 11 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,19,23}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_17_19_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,121,187,209,253,289,323,361,391,437,529}) (t:=26) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 26, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_17_19_29 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,209}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_17_19_31 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 31 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_13_17_19_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 13 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17,23}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_11_13 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 13 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (insert 7 (∅:Finset ℕ)))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,13,49,77,91,143,343}) (t:=19) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 19, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 11 (insert 7 (∅:Finset ℕ)))) → i.val=17 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 at choices
  rcases choices with rfl
  · exact absent_7_11_13_17 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_11_17 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,17,49,77,119,121,187,343,539}) (t:=23) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 23, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))) → i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 at choices
  rcases choices with rfl
  · exact absent_7_11_17_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_11_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 11 (insert 7 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,19,49,77,133,209,343,361}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 24, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 11 (insert 7 (∅:Finset ℕ)))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact absent_7_11_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_11_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 11 (insert 7 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_13_17 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 17 (insert 13 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 7 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,13,17,119}) (t:=18) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_17_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (insert 17 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 7 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,17,19,49,119,133,289,323,343,361,833}) (t:=21) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 21, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 7 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_19_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 19 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 7 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_13_17 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,121,143,169,187,221,289,1331,1573,1859}) (t:=25) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))) → i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl
  · exact absent_11_13_17_19 data ins remaining
  · exact absent_11_13_17_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_13_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,19,121,143,169,209,247,361}) (t:=26) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 26, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact absent_11_13_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_13_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (insert 11 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_17_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,121,187,209,289,323,361,1331,2057}) (t:=34) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 34, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))) → i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl
  · exact absent_11_17_19_23 data ins remaining
  · exact absent_11_17_19_29 data ins remaining
  · exact absent_11_17_19_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_17_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,23,121,187,253,391,529}) (t:=27) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 27, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_17_29 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 29 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 11 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,29}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_17_31 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 31 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 11 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_19_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,23,121,209,253,361,437,529}) (t:=28) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 28, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_19_29 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 29 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 11 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,29}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_19_31 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 31 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 11 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,31}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_13_17_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (insert 17 (insert 13 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17,19,221,247,361}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 24, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact absent_13_17_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_13_17_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 17 (insert 13 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 13 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17,23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_13_19_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 19 (insert 13 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 13 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_17_19_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,23,289,323,361,391,437,529}) (t:=25) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 17 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_17_19_29 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 29 (insert 19 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 17 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,29}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_11 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 11 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 11 (insert 7 (∅:Finset ℕ))),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,49,77,343}) (t:=25) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (insert 7 (∅:Finset ℕ))) → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact absent_7_11_13 data ins remaining
  · exact absent_7_11_17 data ins remaining
  · exact absent_7_11_19 data ins remaining
  · exact absent_7_11_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_13 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 13 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 13 (insert 7 (∅:Finset ℕ))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,13,49,91,169,343,637}) (t:=19) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 19, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 7 (∅:Finset ℕ))) → i.val=17 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 at choices
  rcases choices with rfl
  · exact absent_7_13_17 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_17 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 17 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 7 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,17,49,119}) (t:=23) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 23, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 7 (∅:Finset ℕ))) → i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 at choices
  rcases choices with rfl
  · exact absent_7_17_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 7 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,19,49,133}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 24, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 7 (∅:Finset ℕ))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact absent_7_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 7 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,23}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_13 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 13 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (∅:Finset ℕ))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,143}) (t:=27) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 27, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 11 (∅:Finset ℕ))) → i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl
  · exact absent_11_13_17 data ins remaining
  · exact absent_11_13_19 data ins remaining
  · exact absent_11_13_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_17 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 17 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,187}) (t:=33) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 33, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 11 (∅:Finset ℕ))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact absent_11_17_19 data ins remaining
  · exact absent_11_17_23 data ins remaining
  · exact absent_11_17_29 data ins remaining
  · exact absent_11_17_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 11 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,209,361}) (t:=34) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 34, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 11 (∅:Finset ℕ))) → i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl
  · exact absent_11_19_23 data ins remaining
  · exact absent_11_19_29 data ins remaining
  · exact absent_11_19_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 11 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,23,121,253}) (t:=28) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 28, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 11 (∅:Finset ℕ))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_29 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 29 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 29 (insert 11 (∅:Finset ℕ))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,29}) (t:=30) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11_31 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 31 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 31 (insert 11 (∅:Finset ℕ))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11}) (t:=32) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_13_17 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 17 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17}) (t:=25) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (∅:Finset ℕ))) → i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl
  · exact absent_13_17_19 data ins remaining
  · exact absent_13_17_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_13_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,19,169,247,361}) (t:=25) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 13 (∅:Finset ℕ))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact absent_13_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_13_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,23}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_17_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,361}) (t:=31) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 31, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (∅:Finset ℕ))) → i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl
  · exact absent_17_19_23 data ins remaining
  · exact absent_17_19_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_17_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,23}) (t:=26) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 26, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (∅:Finset ℕ))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_17_29 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 29 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (∅:Finset ℕ))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17}) (t:=30) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_19_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (insert 19 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,23,361}) (t:=27) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 27, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (∅:Finset ℕ))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_19_29 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 29 (insert 19 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (∅:Finset ℕ))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={29}) (t:=30) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_7 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 7 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 7 (∅:Finset ℕ)),8≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,49}) (t:=24) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 24, 8 ≤ i.val → i.val.Prime → i.val∉(insert 7 (∅:Finset ℕ)) → i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact absent_7_11 data ins remaining
  · exact absent_7_13 data ins remaining
  · exact absent_7_17 data ins remaining
  · exact absent_7_19 data ins remaining
  · exact absent_7_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_11 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 11 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 11 (∅:Finset ℕ)),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11}) (t:=33) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 33, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (∅:Finset ℕ)) → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact absent_11_13 data ins remaining
  · exact absent_11_17 data ins remaining
  · exact absent_11_19 data ins remaining
  · exact absent_11_23 data ins remaining
  · exact absent_11_29 data ins remaining
  · exact absent_11_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_13 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 13 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 13 (∅:Finset ℕ)),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13}) (t:=26) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 26, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (∅:Finset ℕ)) → i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl
  · exact absent_13_17 data ins remaining
  · exact absent_13_19 data ins remaining
  · exact absent_13_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_17 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 17 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 17 (∅:Finset ℕ)),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17}) (t:=30) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 30, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (∅:Finset ℕ)) → i.val=19 ∨ i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl|rfl
  · exact absent_17_19 data ins remaining
  · exact absent_17_23 data ins remaining
  · exact absent_17_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_19 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 19 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 19 (∅:Finset ℕ)),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19}) (t:=31) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 31, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (∅:Finset ℕ)) → i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl
  · exact absent_19_23 data ins remaining
  · exact absent_19_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_23 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 23 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 23 (∅:Finset ℕ)),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={23}) (t:=27) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 27, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (∅:Finset ℕ)) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent_29 {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (insert 29 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 29 (∅:Finset ℕ)),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:=∅) (t:=30) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem absent {S : Finset ℕ} (data : BoxData S 6 (69000000/100000000))
    (sub : (∅:Finset ℕ)⊆S) (lower : ∀r∈S \ (∅:Finset ℕ),7≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:=∅) (t:=30) (k:=6)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 30, 7 ≤ i.val → i.val.Prime → i.val∉(∅:Finset ℕ) → i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absent_7 data ins remaining
  · exact absent_11 data ins remaining
  · exact absent_13 data ins remaining
  · exact absent_17 data ins remaining
  · exact absent_19 data ins remaining
  · exact absent_23 data ins remaining
  · exact absent_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_13_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,13,17,19,25,35,49,65,77,85,95,119}) (t:=20) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_17_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,23,25,29,35,49,55,77,85,119,125,145,161,203,245,253,275}) (t:=30) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_17_23_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 23 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,23,25,31,35,49,77,85,119,125,155,161}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,19,23,25,55,65,85,95,125,143,209,247,253,275}) (t:=24) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,23,25,29,55,65,85,125,143,145,221,253,275,299,319,325,377,391}) (t:=30) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_23_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,23,25,31,65,85,125,143,155,253,275}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_23_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,23,25,37,55,65,85,115,121,125,143,169,185,187,221,253,275,299,325,391,407}) (t:=38) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,29,31,65,85,125,145}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_19_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,23,25,29,55,85,95,125,145,209,253,275,319,391}) (t:=30) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_19_23_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,23,25,31,85,95,125,155}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,31,55,85,125,145,155,253,275}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_29_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,37,55,85,115,121,125,145,185,187,253,275,319,391,407,425,493,529,575,605,629}) (t:=38) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_29_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,41,55,85,115,121,125,145,187,205,253,275,319,391,425,451,493,529,575,605}) (t:=42) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_29_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,43,85,125,145}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_29_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,47,55,85,115,121,125,145,187,235,253,275,319,391}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_37_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,37,41,55,85,115,121,125,185,187,205,253,275,289,391,407,425,451,529,575,605,629,697,851,925,943}) (t:=42) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_37_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,37,43,85,125,185,253}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_37_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,37,47,55,85,115,121,125,185,187,235,253,275,391,407,425,575,629}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_37_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,37,53,55,85,115,121,125,185,187,253,265,275,391,407,425,529,575,605,629}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_37_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,37,55,59,85,115,121,125,185,187,253,275,295,391,407,425}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_37_61 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 61 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,37,55,61,85,115,121,125,185,187,253,275,305,391,407,425,575,629}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_37_67 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 67 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,37,67,85,125,185,253,275}) (t:=68) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_41_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,41,43,85,125,253}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_41_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,41,47,55,85,115,121,125,187,205,235,253,275,391,425,451,575}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_41_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,41,53,55,85,115,121,125,187,205,253,265,275,391,425,451,529,575,605}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_41_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,41,55,59,85,115,121,125,187,205,253,275,295,391,451}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_41_61 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 61 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,41,55,61,85,115,121,125,187,205,253,275,305,391,425,451}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_37_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,37,41,55,85,121,125,145,185,187,205,275,319,407,425,451,493,629}) (t:=42) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_37_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,37,43,85,145}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_37_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,37,47,55,85,125,145,185,187,235,275,319}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_41_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,41,43,85}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_41_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,41,47,55,85,125,145,187,235,275,319}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_41_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,41,43,85}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_41_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,41,47,55,85,121,125,185,187,205,235,275,407,451}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_41_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,41,53,55,85,121,125,185,187,205,265,275,407,425,451,629}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_41_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,41,55,59,85,121,125,185,187,205,275,295}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_41_61 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 61 (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,41,55,61,85,121,125,185,187,205,275,305,407,451}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_13_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,13,17,25,35,49,55,65,77,85,91,119,121,125,143,169,175,187,221,245,275,289,325,343,385,425,455,539,595,605,625,637,715,833,845,847,875,935,1001,1105,1183,1225,1331,1375,1445,1547,1573,1625,1715,1859,1925,2023,2057,2125,2197,2695,2975}) (t:=21) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 21, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) → i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 at choices
  rcases choices with rfl
  · exact four_5_7_11_13_17_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_13_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,13,19,25,35,49,65,77,95,125,133,143,209,245,247,275}) (t:=20) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_13_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,13,23,25,35,49,55,65,77,125,143,161,245,253,275,299,325,343}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,19,25,35,49,55,77,85,95,119,121,125,133,175,187,209,245,275,289,323,343,361,385,425,475,539,595,605,625,665,833,847,875,931,935,1045,1225,1331,1375,1445,1463,1715,1805,1925,2023,2057,2125,2261,2375,2527,2695,2975}) (t:=23) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 23, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_17_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,23,25,35,49,55,77,85,115,119,121,125,161,175,187,245,253,275,289,343,385,391,425,529,539,575,595,605,625,805,833,847,875,935,1127,1225,1265,1309,1331,1375,1445,1715,1771,1925,1955,2023,2057,2125,2645,2695,2737,2783,2875,2975}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 32, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact four_5_7_11_17_23_29 data ins remaining
  · exact four_5_7_11_17_23_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_17_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,25,29,35,49,55,77,85,119,121,125,145,175,187,203,245,275,289,319,343,385,425,493,539,595,605,725,833,841,875,935,1225,1331,1421,1715}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_17_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,25,31,35,49,55,77,85,119,125,155,187,245,275,341,343}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_17_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,25,35,37,49,55,77,85,119,121,125,185,187,245,259,275,343,407,425,539,595,605,629}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_17_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,25,35,41,49,55,77,85,119,121,125,187,205,245,275,287,343,451,539}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_17_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,25,35,43,77,85,119}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,19,23,25,35,49,55,77,95,115,125,133,161,209,245,253,275,343,361}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,23,25,29,35,49,55,77,125,145,161,203,245,253,275,319,343}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_23_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,23,25,31,35,49,77,125,155,161}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,25,29,31,35,49,77,145}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_13_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,13,17,19,25,35,65,85}) (t:=20) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,19,25,55,65,85,95,121,125,143,169,187,209,221,247,275,289,323,325,361,425,475,605,715,845,935,1105,1235,1331,1445,1573,1625,1859,2057,2125,2197,2375}) (t:=27) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 27, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact four_5_11_13_17_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,23,25,55,65,85,115,121,125,143,169,187,221,253,275,289,299,325,391,425,529,575,605,625,715,845,935,1105,1265,1331,1375,1445,1495,1573,1625,1859,1955,2057,2125,2197,2645}) (t:=41) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 41, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) → i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_11_13_17_23_29 data ins remaining
  · exact four_5_11_13_17_23_31 data ins remaining
  · exact four_5_11_13_17_23_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,29,55,65,85,121,125,143,145,169,187,221,275,289,319,325,377,425,493,605,625,715,725,841,845,935,1105,1331,1375,1445,1573,1595,1625,1859,2057,2125,2197,2465}) (t:=34) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 34, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) → i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 at choices
  rcases choices with rfl
  · exact four_5_11_13_17_29_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,31,55,65,85,121,125,143,155,169,187,221,275,325,341,403}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,37,55,65,85,121,125,143,169,185,187,221,275,289,325,407,425,481,605,625,629,715,845,925,935,1105,1331,1369,1375,1445,1573,1625,1859,2035,2057,2125,2197,2405}) (t:=39) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 39, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,41,55,65,85,121,125,143,169,187,205,221,275,289,325,425,451,533,605,697,715,845,935,1025,1105,1573,1625,1859}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,43,65,85,125,143}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,47,55,65,85,121,125,143,169,187,221,235,275,325}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,53,55,65,85,125,143,169,187,221,265,275,325}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,19,23,25,55,65,95,115,125,143,169,209,247,253,275,299,325,361,475}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_19_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,19,25,29,65,95,125,143,145,209}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,23,25,29,55,65,115,121,125,143,145,169,253,275,299,319,325,377}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_23_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,23,25,31,65,125,143,155,253}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_23_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,23,25,37,55,65,125,143,169,185,253,275,299,325}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,29,31,65,125,145}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,23,25,55,85,95,115,121,125,187,209,253,275,289,323,361,391,425,437,475,529,575,605,625,935,1045,1265,1331,1375,1445,1805,1955,2057,2125,2185,2299,2375,2645,2783}) (t:=36) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 36, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact four_5_11_17_19_23_29 data ins remaining
  · exact four_5_11_17_19_23_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_19_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,25,29,55,85,95,121,125,145,187,209,275,289,319,323,361,425,475,493,551,605,625,725,841,935,1045,1331,1445,1595,2057,2125,2375}) (t:=31) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 31, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_19_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,25,31,55,85,95,125,155,209,275,341,361}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_19_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,25,37,85,95,125,185,209,275}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_19_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,25,41,55,85,95,121,125,187,205,209,275,323,361,425,451,475,605}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_19_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,25,43,85,95}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_19_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,25,47,55,85,95,125,209,235,275}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,55,85,115,121,125,145,187,253,275,289,319,391,425,493,529,575,605,625,667,725,841,935,1265,1331,1375,1445,1595,1955,2057,2125,2465,2645,2783}) (t:=53) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 53, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_17_23_29_31 data ins remaining
  · exact four_5_11_17_23_29_37 data ins remaining
  · exact four_5_11_17_23_29_41 data ins remaining
  · exact four_5_11_17_23_29_43 data ins remaining
  · exact four_5_11_17_23_29_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,31,55,85,115,121,125,155,187,253,275,289,341,391,425,527,529,575,605,625,713,935,961,1265,1331,1445,1705,1955,2057,2125,2635,2645}) (t:=34) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 34, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,37,55,85,115,121,125,185,187,253,275,289,391,407,425,529,575,605,625,629,851,925,935,1265,1331,1369,1375,1445,1955,2035,2057,2125,2645,2783,2875}) (t:=68) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 68, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) → i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_17_23_37_41 data ins remaining
  · exact four_5_11_17_23_37_43 data ins remaining
  · exact four_5_11_17_23_37_47 data ins remaining
  · exact four_5_11_17_23_37_53 data ins remaining
  · exact four_5_11_17_23_37_59 data ins remaining
  · exact four_5_11_17_23_37_61 data ins remaining
  · exact four_5_11_17_23_37_67 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,41,55,85,115,121,125,187,205,253,275,289,391,425,451,529,575,605,625,697,935,943,1025,1265,1331,1375,1445,1955,2057,2125,2255,2645,2783}) (t:=66) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 66, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) → i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_17_23_41_43 data ins remaining
  · exact four_5_11_17_23_41_47 data ins remaining
  · exact four_5_11_17_23_41_53 data ins remaining
  · exact four_5_11_17_23_41_59 data ins remaining
  · exact four_5_11_17_23_41_61 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,43,55,85,125,215,253,275,391}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,47,55,85,115,121,125,187,235,253,275,289,391,425,517,529,575,605,625,799,935,1081,1175,1265,1331,1375,1445,1955,2057,2125,2209,2585,2645,2783}) (t:=51) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 51, 48 ≤ i.val → i.val.Prime → i.val∉(insert 47 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,53,55,85,115,121,125,187,253,265,275,289,391,425,529,575,583,605,625,901,935,1219,1265,1325,1331,1375,1445,1955,2057,2125,2645,2783,2809,2915}) (t:=55) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 55, 54 ≤ i.val → i.val.Prime → i.val∉(insert 53 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,59,85,115,121,125,187,253,275,295,391,425,529,575,605}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_61 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 61 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,61,85,115,121,125,187,253,275,305,391,425,529,575,605,671,1037}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_67 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 67 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,67,85,125,253,275}) (t:=68) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_71 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 71 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,71,85,115,121,125,187,253,275,355,391,425,529,575,605,781}) (t:=72) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_73 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 73 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,73,85,115,121,125,187,253,275,365,391,425}) (t:=74) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23_79 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 79 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 79 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),80≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,79,85,125,187,253,275,391}) (t:=80) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,31,55,85,121,125,145,155,187,275,319,341,425,493,527,605,725,841,899}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,37,55,85,121,125,145,185,187,275,289,319,407,425,493,605,625,629,725,841,925,935,1073,1331,1369,1375,1445,1595,2035,2057,2125}) (t:=51) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 51, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) → i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_11_17_29_37_41 data ins remaining
  · exact four_5_11_17_29_37_43 data ins remaining
  · exact four_5_11_17_29_37_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,41,55,85,121,125,145,187,205,275,289,319,425,451,493,605,625,697,725,841,935,1025,1331,1375,1445,1595,1681,2057,2125,2255,2465}) (t:=50) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 50, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) → i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl
  · exact four_5_11_17_29_41_43 data ins remaining
  · exact four_5_11_17_29_41_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,43,85,125,145}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,47,55,85,121,125,145,187,235,275,289,319,425,493,605,725,841,1175}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,53,55,85,121,125,145,187,265,275,319,425,493,583,605,725}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,55,59,85,125,145,187,275,295,319}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29_61 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 61 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,55,61,85,121,125,145,187,275,305,319}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_31_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,31,37,55,85,121,125,155,185,187,275,341,407,425,527,605,629,925}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_31_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,31,41,55,85,121,125,155,187,205,275,341,451,527}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_31_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,31,43,85}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_31_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,31,47,85,125,155,235,275}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,41,55,85,121,125,185,187,205,275,289,407,425,451,605,625,629,697,925,935,1025,1331,1369,1375,1445,1517,2035,2057,2125,2255}) (t:=63) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 63, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) → i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_17_37_41_43 data ins remaining
  · exact four_5_11_17_37_41_47 data ins remaining
  · exact four_5_11_17_37_41_53 data ins remaining
  · exact four_5_11_17_37_41_59 data ins remaining
  · exact four_5_11_17_37_41_61 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,43,55,85,125,185,275}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,47,55,85,121,125,185,187,235,275,289,407,425,517,605,625,629,799,925,935,1175,1331,1369,1375,1445,1739,2035,2057,2125,2209,2585}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,53,55,85,121,125,185,187,265,275,289,407,425,583,605,625,629,925,935,1325,1331,1369,1445,1961,2035,2057,2125}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,59,85,121,125,185,187,275,295,407,425,605,629}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_61 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 61 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,61,85,121,125,185,187,275,305,407,425,605,629,925}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_67 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 67 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,67,85,125,185}) (t:=68) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_71 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 71 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,71,85,121,125,185,187,275,355,407,425,605,629}) (t:=72) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37_73 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 73 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,73,85,125,185,275}) (t:=74) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_41_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,43,55,85,125,275}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_41_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,47,55,85,121,125,187,205,235,275,289,425,451,517,605,625,697,799,935,1025,1175,1331,1445,2057,2125,2209,2255,2585}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_41_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,53,55,85,121,125,187,205,265,275,289,425,451,583,605,697,935,1025,1325,1331,1445,2057,2125,2255}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_41_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,59,85,121,125,187,205,275,295,425,451}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_41_61 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 61 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,61,85,121,125,187,205,275,305,425,451,605,697}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_41_67 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 67 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,67,85,125}) (t:=68) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_41_71 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 71 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,71,85,121,125,187,205,275,425,451,605}) (t:=72) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_41_73 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 73 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,73,85,121,125,187,205,275}) (t:=74) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_47_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,47,53,55,85,121,125,187,235,265,275,425,583,605}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_47_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,47,55,59,85,125,235,275,295}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_47_61 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 61 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,47,55,61,85,125,235,275,305}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_53_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,53,55,59,85,125,187,265,275,295}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_53_61 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 61 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,53,55,61,85,121,125,187,265,275,305}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_53_67 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 67 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,53,67,85}) (t:=68) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_19_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,23,25,29,55,95,125,145,209,253,275,319,361}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_19_23_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,23,25,31,95,125}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_19_23_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,23,25,37,95}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_19_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,25,29,31,95}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,29,31,125,145,155,253,275}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_29_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,29,37,55,115,121,125,145,185,253,275,319,407,529,575,605}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_29_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,29,41,55,115,121,125,145,205,253,275,319}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_29_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,29,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_37_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,37,41,55,115,121,125,185,205,253,275,407,451,529,575,605}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_37_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,37,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_37_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,37,47,55,125,185,235,253,275}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_41_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,41,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_41_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,41,47,55,125,235,253,275}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_29_37_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 37 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,37,41,55,121,125,145,185,275,319}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_29_37_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 37 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 37 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,37,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_29_41_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 41 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_37_41_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 41 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,41,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_37_41_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 41 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 41 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,41,47,125,185,235}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_17_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,17,19,23,25,65,85,95}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_23_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,23,25,29,31}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_13 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,13,25,35,49,55,65,77,91,121,125,143,169,175,245,275,325,343,385,455,539,605,637,715,845,875,1001,1183,1225,1625,1715,1859}) (t:=28) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 28, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) → i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_7_11_13_17 data ins remaining
  · exact four_5_7_11_13_19 data ins remaining
  · exact four_5_7_11_13_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,25,35,49,55,77,85,119,121,125,175,187,245,275,289,343,385,425,539,595,605,625,833,847,875,935,1225,1331,1445,1715,1925,2023,2057,2125}) (t:=46) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 46, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_7_11_17_19 data ins remaining
  · exact four_5_7_11_17_23 data ins remaining
  · exact four_5_7_11_17_29 data ins remaining
  · exact four_5_7_11_17_31 data ins remaining
  · exact four_5_7_11_17_37 data ins remaining
  · exact four_5_7_11_17_41 data ins remaining
  · exact four_5_7_11_17_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,19,25,35,49,55,77,95,121,125,133,175,209,245,275,343,361,385,475,539,605,625,665,847,875,931,1045,1225,1331,1463,1715,1805,1925,2375,2527,2695}) (t:=29) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 29, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact four_5_7_11_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,23,25,35,49,55,77,115,121,125,161,175,245,253,275,343,385,529,539,575,605,805,847,875,1127,1225,1265,1331,1715}) (t:=37) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 37, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact four_5_7_11_23_29 data ins remaining
  · exact four_5_7_11_23_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,25,29,35,49,55,77,121,125,145,175,203,245,275,319,343,385,539,605,625,725,841,847,875,1015,1225,1331,1421,1595,1715,1925,2233}) (t:=33) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 33, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) → i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 at choices
  rcases choices with rfl
  · exact four_5_7_11_29_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,25,31,35,49,55,77,121,125,155,245,275,341,343}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,25,35,37,49,55,77,121,125,185,245,259,275,343,407,539,605}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,25,35,41,49,55,77,125,245,275,287}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,25,35,43}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_13_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,13,17,25,35,49,65,85,91,119,125,169,175,221,245,289,325,343,425,455,595,637,833,845,1105,1225}) (t:=22) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 22, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))) → i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 at choices
  rcases choices with rfl
  · exact four_5_7_13_17_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_13_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,13,19,25,35,49,65,95,125,133,247}) (t:=20) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_13_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,13,23,25,35,49,65,125}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,17,19,25,35,49,85,95,119,125,133,175,245,289,323,343,361,425,475,595,665,833,875,1225,1715}) (t:=23) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 23, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_17_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,17,23,25,35,49,85,115,119,125,161,175,245,289,343,391,425,529,575,595,833,875,1127,1225,1715,1955}) (t:=27) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 27, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_17_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,17,25,29,35,49,85,119,125,145}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_17_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,17,25,31,35,85}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 7 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,19,23,25,35,49,95,125,133}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 7 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,23,25,29,35,49}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,55,65,85,121,125,143,169,187,221,275,289,325,425,605,625,715,845,935,1105,1331,1375,1445,1573,1625,1859,2057,2125,2197,2431,2873}) (t:=55) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 55, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_13_17_19 data ins remaining
  · exact four_5_11_13_17_23 data ins remaining
  · exact four_5_11_13_17_29 data ins remaining
  · exact four_5_11_13_17_31 data ins remaining
  · exact four_5_11_13_17_37 data ins remaining
  · exact four_5_11_13_17_41 data ins remaining
  · exact four_5_11_13_17_43 data ins remaining
  · exact four_5_11_13_17_47 data ins remaining
  · exact four_5_11_13_17_53 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,19,25,55,65,95,121,125,143,169,209,247,275,325,361,475,605,625,715,845,1235,1331,1573,1625,1859,2197,2375}) (t:=31) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 31, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl
  · exact four_5_11_13_19_23 data ins remaining
  · exact four_5_11_13_19_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,23,25,55,65,115,121,125,143,169,253,275,299,325,529,575,605,625,715,845,1265,1331,1495,1573,1625,1859,2197,2645}) (t:=40) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 40, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_11_13_23_29 data ins remaining
  · exact four_5_11_13_23_31 data ins remaining
  · exact four_5_11_13_23_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,29,55,65,121,125,143,145,169,275,319,325,377,605,625,715,725,841,845,1331,1573,1595,1625,1859,2197}) (t:=36) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 36, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 at choices
  rcases choices with rfl
  · exact four_5_11_13_29_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,31,55,65,121,125,143,155,169,275,325,341,403,605}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,37,55,65,121,125,143,169,185,275,325,407,481,605,625,715,845,925,1331,1369,1573,1625,1859,2035,2197}) (t:=39) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 39, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,41,55,65,121,125,143,169,205,275,325,451,605,845}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,43,65}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,47,65,125,143,235}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,25,55,85,95,121,125,187,209,275,289,323,361,425,475,605,625,935,1045,1331,1445,2057,2125,2375}) (t:=51) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 51, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_17_19_23 data ins remaining
  · exact four_5_11_17_19_29 data ins remaining
  · exact four_5_11_17_19_31 data ins remaining
  · exact four_5_11_17_19_37 data ins remaining
  · exact four_5_11_17_19_41 data ins remaining
  · exact four_5_11_17_19_43 data ins remaining
  · exact four_5_11_17_19_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,85,115,121,125,187,253,275,289,391,425,529,575,605,625,935,1265,1331,1375,1445,1955,2057,2125,2645,2783}) (t:=81) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 81, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_17_23_29 data ins remaining
  · exact four_5_11_17_23_31 data ins remaining
  · exact four_5_11_17_23_37 data ins remaining
  · exact four_5_11_17_23_41 data ins remaining
  · exact four_5_11_17_23_43 data ins remaining
  · exact four_5_11_17_23_47 data ins remaining
  · exact four_5_11_17_23_53 data ins remaining
  · exact four_5_11_17_23_59 data ins remaining
  · exact four_5_11_17_23_61 data ins remaining
  · exact four_5_11_17_23_67 data ins remaining
  · exact four_5_11_17_23_71 data ins remaining
  · exact four_5_11_17_23_73 data ins remaining
  · exact four_5_11_17_23_79 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,55,85,121,125,145,187,275,289,319,425,493,605,625,725,841,935,1331,1375,1445,1595,2057,2125}) (t:=67) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 67, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_17_29_31 data ins remaining
  · exact four_5_11_17_29_37 data ins remaining
  · exact four_5_11_17_29_41 data ins remaining
  · exact four_5_11_17_29_43 data ins remaining
  · exact four_5_11_17_29_47 data ins remaining
  · exact four_5_11_17_29_53 data ins remaining
  · exact four_5_11_17_29_59 data ins remaining
  · exact four_5_11_17_29_61 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,31,55,85,121,125,155,187,275,289,341,425,527,605,625,935,961,1331,1375,1445,1705,2057,2125,2635}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 48, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact four_5_11_17_31_37 data ins remaining
  · exact four_5_11_17_31_41 data ins remaining
  · exact four_5_11_17_31_43 data ins remaining
  · exact four_5_11_17_31_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,85,121,125,185,187,275,289,407,425,605,625,629,925,935,1331,1369,1375,1445,2035,2057,2125}) (t:=78) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 78, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_17_37_41 data ins remaining
  · exact four_5_11_17_37_43 data ins remaining
  · exact four_5_11_17_37_47 data ins remaining
  · exact four_5_11_17_37_53 data ins remaining
  · exact four_5_11_17_37_59 data ins remaining
  · exact four_5_11_17_37_61 data ins remaining
  · exact four_5_11_17_37_67 data ins remaining
  · exact four_5_11_17_37_71 data ins remaining
  · exact four_5_11_17_37_73 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,85,121,125,187,205,275,289,425,451,605,625,697,935,1025,1331,1375,1445,2057,2125,2255}) (t:=77) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 77, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_17_41_43 data ins remaining
  · exact four_5_11_17_41_47 data ins remaining
  · exact four_5_11_17_41_53 data ins remaining
  · exact four_5_11_17_41_59 data ins remaining
  · exact four_5_11_17_41_61 data ins remaining
  · exact four_5_11_17_41_67 data ins remaining
  · exact four_5_11_17_41_71 data ins remaining
  · exact four_5_11_17_41_73 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,43,55,85,121,125,187,215,275,425,473,605}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,47,55,85,121,125,187,235,275,289,425,517,605,799,935,1175,1331,1445,2057,2125,2209,2585}) (t:=65) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 65, 48 ≤ i.val → i.val.Prime → i.val∉(insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_11_17_47_53 data ins remaining
  · exact four_5_11_17_47_59 data ins remaining
  · exact four_5_11_17_47_61 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,53,55,85,121,125,187,265,275,289,425,583,605,625,901,935,1325,1331,1375,1445,2057,2125,2809,2915}) (t:=68) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 68, 54 ≤ i.val → i.val.Prime → i.val∉(insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=59 ∨ i.val=61 ∨ i.val=67 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=59 ∨ p=61 ∨ p=67 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_11_17_53_59 data ins remaining
  · exact four_5_11_17_53_61 data ins remaining
  · exact four_5_11_17_53_67 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,59,85,121,125,187,275,289,295,425,605,649,935,1003,1331,1445,1475,2057,2125}) (t:=61) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 61, 60 ≤ i.val → i.val.Prime → i.val∉(insert 59 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_61 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 61 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,61,85,121,125,187,275,289,305,425,605,625,671,935,1037,1331,1375,1445,2057,2125}) (t:=64) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 64, 62 ≤ i.val → i.val.Prime → i.val∉(insert 61 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_67 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 67 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,67,85,125}) (t:=68) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_71 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 71 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,71,85,121,125,187,275,289,355,425,605,781,1207}) (t:=72) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_73 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 73 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,73,85,121,125,187,275,365}) (t:=74) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_79 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 79 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 79 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),80≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,85,125,275}) (t:=80) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17_83 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 83 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 83 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),84≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,83,85,121,125,187,275}) (t:=84) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,23,25,55,95,115,121,125,209,253,275,361,437,475,529,575,605,1265,1331,2185,2375}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 38, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_11_19_23_29 data ins remaining
  · exact four_5_11_19_23_31 data ins remaining
  · exact four_5_11_19_23_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_19_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,25,29,55,95,121,125,145,209,275,319,361,475,551,605,625,725,841,1045,1331,1595,2375}) (t:=34) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 34, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 at choices
  rcases choices with rfl
  · exact four_5_11_19_29_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_19_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,25,31,55,95,125,155,209,275,341}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_19_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,25,37,95,125}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_19_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,25,41,55,95,125,209,275,361}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_19_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,25,43}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,29,55,115,121,125,145,253,275,319,529,575,605,625,667,725,841,1265,1331,1595}) (t:=46) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 46, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact four_5_11_23_29_31 data ins remaining
  · exact four_5_11_23_29_37 data ins remaining
  · exact four_5_11_23_29_41 data ins remaining
  · exact four_5_11_23_29_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,31,55,115,121,125,155,253,275,341,529,575,605,713,961,1265,1705}) (t:=37) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 37, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,37,55,115,121,125,185,253,275,407,529,575,605,625,851,925,1265,1331,1369,2035,2645}) (t:=51) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 51, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_11_23_37_41 data ins remaining
  · exact four_5_11_23_37_43 data ins remaining
  · exact four_5_11_23_37_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,41,55,115,121,125,205,253,275,451,529,575,605,625,943,1025,1265,1331,1375,2255,2645}) (t:=50) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 50, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl
  · exact four_5_11_23_41_43 data ins remaining
  · exact four_5_11_23_41_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,43,125}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,47,55,115,121,125,235,253,275,529,575,605}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,53,55,115,121,125,253,265,275}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,59,125,253,275}) (t:=60) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,31,55,121,125,145,155,275,319,341,605,725,841,899,961,1331,1595,1705}) (t:=33) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 33, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_29_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,37,55,121,125,145,185,275,319,407,605,725,841,925,1073,1331,1369,2035}) (t:=45) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 45, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl
  · exact four_5_11_29_37_41 data ins remaining
  · exact four_5_11_29_37_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_29_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,41,55,121,125,145,205,275,319,451,605,625,725,841,1025,1331,1375,1595,1681,2255}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 44, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 at choices
  rcases choices with rfl
  · exact four_5_11_29_41_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_29_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,43}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_29_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,47,55,125,145,235,275}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_29_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,53,125,145,265,275}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_31_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,31,37,55,121,125,155,185,275,341,407,605}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_31_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,31,41,55,125,155,275}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_31_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,43}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_37_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,41,55,121,125,185,205,275,407,451,605,925,1025,1331,1369,1517,2035,2255}) (t:=49) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 49, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl
  · exact four_5_11_37_41_43 data ins remaining
  · exact four_5_11_37_41_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_37_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,43}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_37_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,47,55,121,125,185,235,275,407}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_37_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,53,55,125,185,265,275}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_41_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,41,43}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_41_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,41,47,55,121,125,205,235,275}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_41_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,41,53,55,125,265,275}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,17,19,25,65,85,95,125,169,221,247,289,323,325,361,425,475,625,845,1105,1235,1445,1625,1805,2125,2197,2375,2873}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 24, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact four_5_13_17_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_17_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,17,23,25,65,85,115,125,169,221,289,299,325,391,425,529,575,625,845,1105,1445,1495,1625,1955,2125,2197,2645,2873}) (t:=29) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 29, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_17_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,17,25,29,65,85,125,145,221,325,377}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_17_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,17,25,31,65,85}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 13 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 13 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,19,23,25,65,95,125,247,299}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 13 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 13 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,23,25,29,65,145}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_23_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 23 (insert 13 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 13 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,23,25,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,19,23,25,85,95,115,125,289,323,361,391,425,437,475,529,575,625,1445,1805,1955,2125,2185,2375,2645}) (t:=28) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 28, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_19_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,19,25,29,85,95,125,145}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_19_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,19,25,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,23,25,29,85,115,125,145,289,391,425,493,529,575,625,667,725,841,1445,1955,2125,2465,2645}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 32, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))) → i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 at choices
  rcases choices with rfl
  · exact four_5_17_23_29_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_23_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,23,25,31,85,125,155}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_23_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,23,25,37,85,115,125,185,391,425,575}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_23_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,23,25,41,85,125}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_23_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,23,25,43,85}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,29,31,85,145}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_29_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,29,37,85,125,145}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_37_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 37 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 17 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,37,41,85,125}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_19_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 19 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 19 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,19,23,25,29}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_23_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 23 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 23 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,23,25,29,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_7_11_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,17,19,49,77,119,133}) (t:=20) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_13_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,19,121,143,169,187,209,221,247,289,323,361,1331,1573,1859}) (t:=20) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_17_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,209,253,391}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_11 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,25,35,49,55,77,121,125,175,245,275,343,385,539,605,847,875,1225,1331,1715}) (t:=44) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 44, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))) → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_7_11_13 data ins remaining
  · exact four_5_7_11_17 data ins remaining
  · exact four_5_7_11_19 data ins remaining
  · exact four_5_7_11_23 data ins remaining
  · exact four_5_7_11_29 data ins remaining
  · exact four_5_7_11_31 data ins remaining
  · exact four_5_7_11_37 data ins remaining
  · exact four_5_7_11_41 data ins remaining
  · exact four_5_7_11_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_13 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,13,25,35,49,65,91,125,169,245,325,343,455}) (t:=26) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 26, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))) → i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_7_13_17 data ins remaining
  · exact four_5_7_13_19 data ins remaining
  · exact four_5_7_13_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,17,25,35,49,85,119,125,175,245,289,343,425,595,833,1225}) (t:=34) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 34, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact four_5_7_17_19 data ins remaining
  · exact four_5_7_17_23 data ins remaining
  · exact four_5_7_17_29 data ins remaining
  · exact four_5_7_17_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 7 (insert 5 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,19,25,35,49,95,125,133,245,343,361,475}) (t:=27) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 27, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 7 (insert 5 (∅:Finset ℕ)))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact four_5_7_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 7 (insert 5 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,23,25,35,49,115,125,161,175,245,343,529,575,625,805,875,1127,1225,1715}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 30, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 7 (insert 5 (∅:Finset ℕ)))) → i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 at choices
  rcases choices with rfl
  · exact four_5_7_23_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 7 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,25,29,35,49,125,145,203,245}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 7 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,25,31,35}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_13 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,55,65,121,125,143,169,275,325,605,625,715,845,1331,1375,1573,1625,1859,2197}) (t:=48) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 48, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_13_17 data ins remaining
  · exact four_5_11_13_19 data ins remaining
  · exact four_5_11_13_23 data ins remaining
  · exact four_5_11_13_29 data ins remaining
  · exact four_5_11_13_31 data ins remaining
  · exact four_5_11_13_37 data ins remaining
  · exact four_5_11_13_41 data ins remaining
  · exact four_5_11_13_43 data ins remaining
  · exact four_5_11_13_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,85,121,125,187,275,289,425,605,625,935,1331,1445,2057,2125}) (t:=84) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 84, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_17_19 data ins remaining
  · exact four_5_11_17_23 data ins remaining
  · exact four_5_11_17_29 data ins remaining
  · exact four_5_11_17_31 data ins remaining
  · exact four_5_11_17_37 data ins remaining
  · exact four_5_11_17_41 data ins remaining
  · exact four_5_11_17_43 data ins remaining
  · exact four_5_11_17_47 data ins remaining
  · exact four_5_11_17_53 data ins remaining
  · exact four_5_11_17_59 data ins remaining
  · exact four_5_11_17_61 data ins remaining
  · exact four_5_11_17_67 data ins remaining
  · exact four_5_11_17_71 data ins remaining
  · exact four_5_11_17_73 data ins remaining
  · exact four_5_11_17_79 data ins remaining
  · exact four_5_11_17_83 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,25,55,95,121,125,209,275,361,475,605,1331}) (t:=46) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 46, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_19_23 data ins remaining
  · exact four_5_11_19_29 data ins remaining
  · exact four_5_11_19_31 data ins remaining
  · exact four_5_11_19_37 data ins remaining
  · exact four_5_11_19_41 data ins remaining
  · exact four_5_11_19_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,55,115,121,125,253,275,529,575,605,625,1265,1331,1375,2645}) (t:=60) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 60, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_23_29 data ins remaining
  · exact four_5_11_23_31 data ins remaining
  · exact four_5_11_23_37 data ins remaining
  · exact four_5_11_23_41 data ins remaining
  · exact four_5_11_23_43 data ins remaining
  · exact four_5_11_23_47 data ins remaining
  · exact four_5_11_23_53 data ins remaining
  · exact four_5_11_23_59 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,55,121,125,145,275,319,605,725,841,1331,1595}) (t:=54) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 54, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_29_31 data ins remaining
  · exact four_5_11_29_37 data ins remaining
  · exact four_5_11_29_41 data ins remaining
  · exact four_5_11_29_43 data ins remaining
  · exact four_5_11_29_47 data ins remaining
  · exact four_5_11_29_53 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 11 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,31,55,121,125,155,275,341,605,961}) (t:=45) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 45, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_11_31_37 data ins remaining
  · exact four_5_11_31_41 data ins remaining
  · exact four_5_11_31_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,55,121,125,185,275,407,605,925,1331,1369,2035}) (t:=59) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 59, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 ∨ p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact four_5_11_37_41 data ins remaining
  · exact four_5_11_37_43 data ins remaining
  · exact four_5_11_37_47 data ins remaining
  · exact four_5_11_37_53 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,41,55,121,125,205,275,451,605,625,1025,1331,2255}) (t:=58) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 58, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_11_41_43 data ins remaining
  · exact four_5_11_41_47 data ins remaining
  · exact four_5_11_41_53 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 11 (insert 5 (∅:Finset ℕ)))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,43,55,125,275}) (t:=44) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 11 (insert 5 (∅:Finset ℕ)))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,47,55,121,125,235,275,517,605,1175,1331}) (t:=53) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 53, 48 ≤ i.val → i.val.Prime → i.val∉(insert 47 (insert 11 (insert 5 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_53 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 53 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 11 (insert 5 (∅:Finset ℕ)))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,53,55,121,125,265,275,583,605,625,1325,1331,2809}) (t:=54) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_59 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 59 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 11 (insert 5 (∅:Finset ℕ)))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,59,125,275}) (t:=60) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11_61 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 61 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 11 (insert 5 (∅:Finset ℕ)))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,61,125,275}) (t:=62) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,17,25,65,85,125,169,221,289,325,425,845,1105,1445,1625}) (t:=37) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 37, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact four_5_13_17_19 data ins remaining
  · exact four_5_13_17_23 data ins remaining
  · exact four_5_13_17_29 data ins remaining
  · exact four_5_13_17_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 13 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (insert 5 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,19,25,65,95,125,169,247,325,361}) (t:=28) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 28, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 13 (insert 5 (∅:Finset ℕ)))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact four_5_13_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 13 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (insert 5 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,23,25,65,115,125,169,299,325,529,575,845,1625}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 32, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 13 (insert 5 (∅:Finset ℕ)))) → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact four_5_13_23_29 data ins remaining
  · exact four_5_13_23_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 13 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 13 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,25,29,65,125,145,169,325,377,725,841,845}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 13 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 13 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,25,31,65}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,19,25,85,95,125,289,323,361,425,475}) (t:=36) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 36, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))) → i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_17_19_23 data ins remaining
  · exact four_5_17_19_29 data ins remaining
  · exact four_5_17_19_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,23,25,85,115,125,289,391,425,529,575,1445,1955}) (t:=44) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 44, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))) → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact four_5_17_23_29 data ins remaining
  · exact four_5_17_23_31 data ins remaining
  · exact four_5_17_23_37 data ins remaining
  · exact four_5_17_23_41 data ins remaining
  · exact four_5_17_23_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,29,85,125,145,289,425,493,625,725,841,1445,2125}) (t:=40) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 40, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 17 (insert 5 (∅:Finset ℕ)))) → i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl
  · exact four_5_17_29_31 data ins remaining
  · exact four_5_17_29_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,31,85,125,155,289,425,527,961}) (t:=35) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 35, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 17 (insert 5 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 17 (insert 5 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,37,85,125,185,289,425,629,925,1369}) (t:=43) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 43, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 17 (insert 5 (∅:Finset ℕ)))) → i.val=41 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 at choices
  rcases choices with rfl
  · exact four_5_17_37_41 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 17 (insert 5 (∅:Finset ℕ)))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,41,85,125,205,289,425,697}) (t:=43) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 43, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 17 (insert 5 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 17 (insert 5 (∅:Finset ℕ)))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,43,85,125}) (t:=44) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17_47 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 47 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 17 (insert 5 (∅:Finset ℕ)))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,47,85}) (t:=48) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 5 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,19,23,25,95,115,125,361,437,475,529,575,2185}) (t:=31) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 31, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 5 (∅:Finset ℕ)))) → i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 at choices
  rcases choices with rfl
  · exact four_5_19_23_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_19_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 19 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,19,25,29,95,125,145,361}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_19_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 19 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,19,25,31}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_23_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 23 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,23,25,29,115,125,145,529,575,667}) (t:=35) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 35, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 23 (insert 5 (∅:Finset ℕ)))) → i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 at choices
  rcases choices with rfl
  · exact four_5_23_29_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_23_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 23 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,23,25,31,125,155}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_23_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 23 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 5 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,23,25,37,115,125,185}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_23_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 23 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 23 (insert 5 (∅:Finset ℕ)))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,23,25,41}) (t:=42) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_29_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 29 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,29,31,145}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_29_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 29 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 5 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,29,37,145}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_37_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 37 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 5 (∅:Finset ℕ)))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,37,41}) (t:=42) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_7_11_13 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 13 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (insert 7 (∅:Finset ℕ)))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,13,49,77,91,121,143,169,343,539,637,1001,1183,1573,1859}) (t:=17) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 17, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 11 (insert 7 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_7_11_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,17,49,77,119,121,187,343}) (t:=21) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 21, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))) → i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 at choices
  rcases choices with rfl
  · exact four_7_11_17_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_7_11_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 11 (insert 7 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,19,49,77,121,133,209,343,361,539,847,931,1331,1463}) (t:=21) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 21, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 11 (insert 7 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_7_13_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 13 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 7 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,13,17}) (t:=18) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_7_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 7 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,17,19,49,119,133}) (t:=20) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_13_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,143,187,221}) (t:=23) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 23, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))) → i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 at choices
  rcases choices with rfl
  · exact four_11_13_17_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_13_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,19,121,143,169,209,247,361}) (t:=23) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 23, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_13_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (insert 11 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,121,187,209,289,323,361}) (t:=29) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 29, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact four_11_17_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_17_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,23,187,253,391}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,23,209,253,361}) (t:=25) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_19_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 11 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,29}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_13_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (insert 13 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17,19,169,221,247,361}) (t:=21) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 21, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_17_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_7 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 7 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 7 (insert 5 (∅:Finset ℕ))),8≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,25,35,49,125,175,245,343,1225}) (t:=35) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 35, 8 ≤ i.val → i.val.Prime → i.val∉(insert 7 (insert 5 (∅:Finset ℕ))) → i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_7_11 data ins remaining
  · exact four_5_7_13 data ins remaining
  · exact four_5_7_17 data ins remaining
  · exact four_5_7_19 data ins remaining
  · exact four_5_7_23 data ins remaining
  · exact four_5_7_29 data ins remaining
  · exact four_5_7_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_11 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 11 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 11 (insert 5 (∅:Finset ℕ))),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,55,121,125,275,605,1331}) (t:=65) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 65, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (insert 5 (∅:Finset ℕ))) → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_11_13 data ins remaining
  · exact four_5_11_17 data ins remaining
  · exact four_5_11_19 data ins remaining
  · exact four_5_11_23 data ins remaining
  · exact four_5_11_29 data ins remaining
  · exact four_5_11_31 data ins remaining
  · exact four_5_11_37 data ins remaining
  · exact four_5_11_41 data ins remaining
  · exact four_5_11_43 data ins remaining
  · exact four_5_11_47 data ins remaining
  · exact four_5_11_53 data ins remaining
  · exact four_5_11_59 data ins remaining
  · exact four_5_11_61 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_13 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 13 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 13 (insert 5 (∅:Finset ℕ))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,25,65,125,169,325,845,1625}) (t:=37) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 37, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 5 (∅:Finset ℕ))) → i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact four_5_13_17 data ins remaining
  · exact four_5_13_19 data ins remaining
  · exact four_5_13_23 data ins remaining
  · exact four_5_13_29 data ins remaining
  · exact four_5_13_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 5 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,85,125,289,425,1445,2125}) (t:=49) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 49, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 5 (∅:Finset ℕ))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_17_19 data ins remaining
  · exact four_5_17_23 data ins remaining
  · exact four_5_17_29 data ins remaining
  · exact four_5_17_31 data ins remaining
  · exact four_5_17_37 data ins remaining
  · exact four_5_17_41 data ins remaining
  · exact four_5_17_43 data ins remaining
  · exact four_5_17_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 5 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,19,25,95,125,361,475}) (t:=36) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 36, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 5 (∅:Finset ℕ))) → i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_5_19_23 data ins remaining
  · exact four_5_19_29 data ins remaining
  · exact four_5_19_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 5 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,23,25,115,125,575}) (t:=43) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 43, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 5 (∅:Finset ℕ))) → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact four_5_23_29 data ins remaining
  · exact four_5_23_31 data ins remaining
  · exact four_5_23_37 data ins remaining
  · exact four_5_23_41 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_29 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 29 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 29 (insert 5 (∅:Finset ℕ))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,29,125,145,725}) (t:=40) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 40, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 5 (∅:Finset ℕ))) → i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl
  · exact four_5_29_31 data ins remaining
  · exact four_5_29_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_31 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 31 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 31 (insert 5 (∅:Finset ℕ))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,31,125,155}) (t:=36) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 36, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 5 (∅:Finset ℕ))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_37 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 37 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 37 (insert 5 (∅:Finset ℕ))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,37,125,185}) (t:=42) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 42, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 5 (∅:Finset ℕ))) → i.val=41 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 at choices
  rcases choices with rfl
  · exact four_5_37_41 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_41 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 41 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 41 (insert 5 (∅:Finset ℕ))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,41,125}) (t:=42) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5_43 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 43 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 43 (insert 5 (∅:Finset ℕ))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,43}) (t:=44) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_7_11 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 11 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 11 (insert 7 (∅:Finset ℕ))),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,49,77,343}) (t:=23) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 23, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (insert 7 (∅:Finset ℕ))) → i.val=13 ∨ i.val=17 ∨ i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 ∨ p=19 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_7_11_13 data ins remaining
  · exact four_7_11_17 data ins remaining
  · exact four_7_11_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_7_13 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 13 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 13 (insert 7 (∅:Finset ℕ))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,13,49,91,169,343}) (t:=18) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 18, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 7 (∅:Finset ℕ))) → i.val=17 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 at choices
  rcases choices with rfl
  · exact four_7_13_17 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_7_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 7 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,17,49,119}) (t:=21) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 21, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 7 (∅:Finset ℕ))) → i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 at choices
  rcases choices with rfl
  · exact four_7_17_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_7_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 7 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,19,49,133}) (t:=22) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 22, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 7 (∅:Finset ℕ))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_13 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 13 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (∅:Finset ℕ))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,121,143,169,1859}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 24, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 11 (∅:Finset ℕ))) → i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_11_13_17 data ins remaining
  · exact four_11_13_19 data ins remaining
  · exact four_11_13_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,121,187}) (t:=29) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 29, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 11 (∅:Finset ℕ))) → i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl
  · exact four_11_17_19 data ins remaining
  · exact four_11_17_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 11 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,209,361}) (t:=30) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 30, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 11 (∅:Finset ℕ))) → i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl
  · exact four_11_19_23 data ins remaining
  · exact four_11_19_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 11 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,23,121,253,529,1331}) (t:=25) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 11 (∅:Finset ℕ))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_13_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17}) (t:=23) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 23, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (∅:Finset ℕ))) → i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 at choices
  rcases choices with rfl
  · exact four_13_17_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_13_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,19,247}) (t:=23) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 23, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 13 (∅:Finset ℕ))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_13_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_17_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,289,323,361}) (t:=27) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 27, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (∅:Finset ℕ))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact four_17_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_17_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,23}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_19_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (insert 19 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,23,361,437,529}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_5 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 5 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 5 (∅:Finset ℕ)),6≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,125}) (t:=47) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 47, 6 ≤ i.val → i.val.Prime → i.val∉(insert 5 (∅:Finset ℕ)) → i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5_7 data ins remaining
  · exact four_5_11 data ins remaining
  · exact four_5_13 data ins remaining
  · exact four_5_17 data ins remaining
  · exact four_5_19 data ins remaining
  · exact four_5_23 data ins remaining
  · exact four_5_29 data ins remaining
  · exact four_5_31 data ins remaining
  · exact four_5_37 data ins remaining
  · exact four_5_41 data ins remaining
  · exact four_5_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_7 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 7 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 7 (∅:Finset ℕ)),8≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7}) (t:=23) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 23, 8 ≤ i.val → i.val.Prime → i.val∉(insert 7 (∅:Finset ℕ)) → i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=11 ∨ p=13 ∨ p=17 ∨ p=19 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact four_7_11 data ins remaining
  · exact four_7_13 data ins remaining
  · exact four_7_17 data ins remaining
  · exact four_7_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_11 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 11 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 11 (∅:Finset ℕ)),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,121,1331}) (t:=29) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 29, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (∅:Finset ℕ)) → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact four_11_13 data ins remaining
  · exact four_11_17 data ins remaining
  · exact four_11_19 data ins remaining
  · exact four_11_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_13 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 13 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 13 (∅:Finset ℕ)),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13}) (t:=24) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 24, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (∅:Finset ℕ)) → i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl
  · exact four_13_17 data ins remaining
  · exact four_13_19 data ins remaining
  · exact four_13_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_17 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 17 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 17 (∅:Finset ℕ)),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17}) (t:=27) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 27, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (∅:Finset ℕ)) → i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl
  · exact four_17_19 data ins remaining
  · exact four_17_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_19 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 19 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 19 (∅:Finset ℕ)),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19}) (t:=28) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 28, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (∅:Finset ℕ)) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact four_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_23 {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (insert 23 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 23 (∅:Finset ℕ)),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={23}) (t:=25) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (∅:Finset ℕ)) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem four {S : Finset ℕ} (data : BoxData S 6 (72840000/100000000))
    (sub : (∅:Finset ℕ)⊆S) (lower : ∀r∈S \ (∅:Finset ℕ),5≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:=∅) (t:=28) (k:=6)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 28, 5 ≤ i.val → i.val.Prime → i.val∉(∅:Finset ℕ) → i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_5 data ins remaining
  · exact four_7 data ins remaining
  · exact four_11 data ins remaining
  · exact four_13 data ins remaining
  · exact four_17 data ins remaining
  · exact four_19 data ins remaining
  · exact four_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_11_17_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,17,19,23,49,77,119}) (t:=24) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_17_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,19,23,143,209,221,247,253,299,391}) (t:=24) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_17_19_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,19,29,143,209,221,247,377}) (t:=30) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_17_19_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,19,31}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_17_19_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,19,37}) (t:=38) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_17_19_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,19,41,143,209,221,247,361}) (t:=42) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,29,121,187,209,253,319,323,361,391,437,493,529,667}) (t:=30) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,31,209,253}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,37,209,253}) (t:=38) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,41,121,187,209,253,289,323,361,391,437,451,529,697,779,943}) (t:=42) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,43}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,47,121,187,209,253,323,361,391,437,529}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_53 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 53 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,53,121,187,209,253,289,323,361,391,437,529,583}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_59 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 59 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,59,121,187,209,253,323,361,391}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_61 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 61 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,61,121,187,209,253,323,361,391,529}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_67 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 67 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,67}) (t:=68) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_71 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 71 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,71,121,187,209,253,323,361,391,437,529}) (t:=72) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_73 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 73 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,73,121,187,209,253,361,391}) (t:=74) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_79 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 79 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 79 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),80≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,79,121,187,209,253,289,323,361,391,437,529,869,1331,1343,1817}) (t:=80) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23_83 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 83 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 83 (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),84≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,83,121,187,209,253,323,361,391,529}) (t:=84) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,31}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,37}) (t:=38) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,41,121,187,209,319,323,361,451,493,551,697,779}) (t:=42) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,43}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,47,121,187,209,319,323,361}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29_53 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 53 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,53,121,187,209,319,323,361,493,551,583}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29_59 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 59 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,59,121,187,209,319,361}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29_61 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 61 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,61,121,187,209,319,323,361}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29_67 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 67 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,67}) (t:=68) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29_71 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 71 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,71,121,187,209,319,323,361,493}) (t:=72) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29_73 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 73 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,73,187,209,319,361}) (t:=74) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,43}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,47,121,187,209,323,361,451,697,779}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41_53 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 53 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,53,121,187,209,289,323,361,451,583,697,779,1007}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41_59 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 59 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,59,121,187,209,323,361,451}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41_61 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 61 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,61,121,187,209,323,361,451,697,779}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41_67 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 67 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,67}) (t:=68) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41_71 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 71 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,71,121,187,209,323,361,451,697,779}) (t:=72) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41_73 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 73 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,73,121,187,209,323,361}) (t:=74) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41_79 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 79 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 79 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),80≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,79,121,187,209,289,323,361,451,697,779,869,1331,1343,2057,3179,3239,3553}) (t:=80) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41_83 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 83 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 83 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),84≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,83,121,187,209,323,361,451,697,779}) (t:=84) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41_89 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 89 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 89 (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),90≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,89,121,187,209,323,361}) (t:=90) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_47_53 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 53 (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,47,53,121,187,209,323,361,583}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_47_59 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 59 (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,47,59,209,361}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_47_61 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 61 (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,47,61,121,187,209,361}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_47_67 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 67 (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,47,67}) (t:=68) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_47_71 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 71 (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,47,71,121,187,209,361}) (t:=72) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_53_59 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 59 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,53,59,121,187,209,361}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_53_61 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 61 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,53,61,121,187,209,323,361,583}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_53_67 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 67 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,53,67}) (t:=68) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_53_71 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 71 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,53,71,121,187,209,323,361,583}) (t:=72) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_53_73 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 73 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,53,73,121,187,209,361}) (t:=74) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_53_79 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 79 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 79 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),80≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,53,79,121,187,209,289,323,361,583,869,1007,1331,1343,2057,2809}) (t:=80) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_53_83 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 83 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 83 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),84≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,53,83,121,187,209,323,361,583}) (t:=84) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_53_89 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 89 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 89 (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),90≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,53,89,121,187,209,361}) (t:=90) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_59_61 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 61 (insert 59 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 59 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,59,61,209,361}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_61_67 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 67 (insert 61 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 61 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,61,67}) (t:=68) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_79_83 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 83 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 83 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),84≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,79,83,121,187,209,323,361,869,913}) (t:=84) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_79_89 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 89 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 89 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),90≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,79,89,121,187,209,361}) (t:=90) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_79_97 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 97 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 97 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),98≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,79,97,121,187,209,289,323,361,869,1067,1343}) (t:=98) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_79_101 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 101 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 101 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),102≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,79,101,121,187,209,361}) (t:=102) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_79_103 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 103 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 103 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),104≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,79,103,121,187,209,323,361}) (t:=104) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_79_107 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 107 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 107 (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))),108≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,79,107,121,187,209,361}) (t:=108) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_11_13_17 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 17 (insert 13 (insert 11 (insert 7 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 11 (insert 7 (∅:Finset ℕ))))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,13,17,77,119}) (t:=18) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_11_17_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,17,19,49,77,119,121,133,187,209,289,323,343,361,539,833,847,931,1309,1331,1463,2023,2057,2261,2299,2527,3179,3553,3773,3971,4913,5491,5831,6859}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 24, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact two_7_11_17_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_11_17_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,17,23,77,119}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_11_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (insert 11 (insert 7 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 11 (insert 7 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,19,23,49,77,133,209}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_17_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 7 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 7 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,17,19,23}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_17_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,19,121,143,169,187,209,221,247,289,323,361,1331,1573,1859,2057,2197,2299,2431,2717,2873,3179,3211,3553,3757,3971,4199,4693,4913,5491,6137,6859}) (t:=43) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 43, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))) → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact two_11_13_17_19_23 data ins remaining
  · exact two_11_13_17_19_29 data ins remaining
  · exact two_11_13_17_19_31 data ins remaining
  · exact two_11_13_17_19_37 data ins remaining
  · exact two_11_13_17_19_41 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_17_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,23,121,143,169,187,221,253,299,391}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_17_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,29,143,221}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_17_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 13 (insert 11 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,19,23,121,143,169,209,247,253,299,361,437,529,1331,1573,1859,2197,2717,2783,3971}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_19_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 13 (insert 11 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,19,29,143,209,247,377}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_19_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 13 (insert 11 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,19,31}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_19_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 19 (insert 13 (insert 11 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,19}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,23,121,187,209,253,289,323,361,391,437,529,1331,2057,2299,2783,3179,3553,3971,4301,4807,4913,5491,5819,6137,6647,6859,7429,8303,8993,12167,14641}) (t:=89) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 89, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_11_17_19_23_29 data ins remaining
  · exact two_11_17_19_23_31 data ins remaining
  · exact two_11_17_19_23_37 data ins remaining
  · exact two_11_17_19_23_41 data ins remaining
  · exact two_11_17_19_23_43 data ins remaining
  · exact two_11_17_19_23_47 data ins remaining
  · exact two_11_17_19_23_53 data ins remaining
  · exact two_11_17_19_23_59 data ins remaining
  · exact two_11_17_19_23_61 data ins remaining
  · exact two_11_17_19_23_67 data ins remaining
  · exact two_11_17_19_23_71 data ins remaining
  · exact two_11_17_19_23_73 data ins remaining
  · exact two_11_17_19_23_79 data ins remaining
  · exact two_11_17_19_23_83 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,29,121,187,209,289,319,323,361,493,551,841,1331,2057,2299,3179,3509,3553,3971,4913,5423,5491,6061,6137,6859,8381,9251,9367,10469,14297,14641}) (t:=76) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 76, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_11_17_19_29_31 data ins remaining
  · exact two_11_17_19_29_37 data ins remaining
  · exact two_11_17_19_29_41 data ins remaining
  · exact two_11_17_19_29_43 data ins remaining
  · exact two_11_17_19_29_47 data ins remaining
  · exact two_11_17_19_29_53 data ins remaining
  · exact two_11_17_19_29_59 data ins remaining
  · exact two_11_17_19_29_61 data ins remaining
  · exact two_11_17_19_29_67 data ins remaining
  · exact two_11_17_19_29_71 data ins remaining
  · exact two_11_17_19_29_73 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,31,121,187,209,289,323,341,361,527,589,961,1331,2057,2299,3179,3553,3751,3971,4913,5491,6479}) (t:=35) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 35, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,37,121,187,209,289,323,361,407,629,703,1331,1369,2057,3179,3553}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,41,121,187,209,289,323,361,451,697,779,1331,1681,2057,2299,3179,3553,3971,4913,4961,5491,6137,6859,7667,8569,11849,13243,14641,14801,18491}) (t:=97) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 97, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) → i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 ∨ i.val=89 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 ∨ p=89 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_11_17_19_41_43 data ins remaining
  · exact two_11_17_19_41_47 data ins remaining
  · exact two_11_17_19_41_53 data ins remaining
  · exact two_11_17_19_41_59 data ins remaining
  · exact two_11_17_19_41_61 data ins remaining
  · exact two_11_17_19_41_67 data ins remaining
  · exact two_11_17_19_41_71 data ins remaining
  · exact two_11_17_19_41_73 data ins remaining
  · exact two_11_17_19_41_79 data ins remaining
  · exact two_11_17_19_41_83 data ins remaining
  · exact two_11_17_19_41_89 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,43,209}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,47,121,187,209,289,323,361,517,799,893,1331,2057,2209,2299,3179,3553,3971,4913,5491,5687,6137,6859,8789,9823}) (t:=73) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 73, 48 ≤ i.val → i.val.Prime → i.val∉(insert 47 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) → i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact two_11_17_19_47_53 data ins remaining
  · exact two_11_17_19_47_59 data ins remaining
  · exact two_11_17_19_47_61 data ins remaining
  · exact two_11_17_19_47_67 data ins remaining
  · exact two_11_17_19_47_71 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_53 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,53,121,187,209,289,323,361,583,901,1007,1331,2057,2299,2809,3179,3553,3971,4913,5491,6137,6413,6859,9911,14641,15317,19133}) (t:=90) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 90, 54 ≤ i.val → i.val.Prime → i.val∉(insert 53 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) → i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 ∨ i.val=89 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 ∨ p=89 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_11_17_19_53_59 data ins remaining
  · exact two_11_17_19_53_61 data ins remaining
  · exact two_11_17_19_53_67 data ins remaining
  · exact two_11_17_19_53_71 data ins remaining
  · exact two_11_17_19_53_73 data ins remaining
  · exact two_11_17_19_53_79 data ins remaining
  · exact two_11_17_19_53_83 data ins remaining
  · exact two_11_17_19_53_89 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_59 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 59 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,59,121,187,209,289,323,361,649,1003,1121,1331,2057,2299,3179,3481,3553,3971,4913,5491,6137,6859,7139,11033,12331,14641}) (t:=63) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 63, 60 ≤ i.val → i.val.Prime → i.val∉(insert 59 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) → i.val=61 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=61 at choices
  rcases choices with rfl
  · exact two_11_17_19_59_61 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_61 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 61 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,61,121,187,209,289,323,361,671,1037,1159,1331,2057,2299,3179,3553,3721,3971,4913,5491,6137,6859,7381,11407}) (t:=71) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 71, 62 ≤ i.val → i.val.Prime → i.val∉(insert 61 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) → i.val=67 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=67 at choices
  rcases choices with rfl
  · exact two_11_17_19_61_67 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_67 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 67 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,67}) (t:=68) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_71 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 71 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,71,121,187,209,289,323,361,781,1207,1331,1349,2057,2299,3179,3553,3971,4913,5041,5491,6137,6859,8591,13277,14641,14839}) (t:=73) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 73, 72 ≤ i.val → i.val.Prime → i.val∉(insert 71 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_73 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 73 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,73,121,187,209,289,323,361,803}) (t:=74) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_79 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),80≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,79,121,187,209,289,323,361,869,1331,1343,1501,2057,2299,3179,3553,3971,4913,5491,6137,6241,6859,9559,14773,16511}) (t:=109) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 109, 80 ≤ i.val → i.val.Prime → i.val∉(insert 79 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) → i.val=83 ∨ i.val=89 ∨ i.val=97 ∨ i.val=101 ∨ i.val=103 ∨ i.val=107 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=83 ∨ p=89 ∨ p=97 ∨ p=101 ∨ p=103 ∨ p=107 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_11_17_19_79_83 data ins remaining
  · exact two_11_17_19_79_89 data ins remaining
  · exact two_11_17_19_79_97 data ins remaining
  · exact two_11_17_19_79_101 data ins remaining
  · exact two_11_17_19_79_103 data ins remaining
  · exact two_11_17_19_79_107 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_83 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 83 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 83 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),84≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,83,121,187,209,289,323,361,913,1331,1411,1577,2057}) (t:=84) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_89 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 89 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 89 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),90≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,89,121,187,209,323,361}) (t:=90) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_97 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 97 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 97 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),98≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,97,121,187,209,289,323,361,1067,1331,1649,1843}) (t:=98) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_101 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 101 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 101 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),102≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,101,187,209,361}) (t:=102) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_103 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 103 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 103 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),104≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,103,121,187,209,361}) (t:=104) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_107 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 107 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 107 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),108≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,107,187,209,361}) (t:=108) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19_109 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 109 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 109 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))),110≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,109,187,209,361}) (t:=110) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_23_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 17 (insert 11 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,23,29,121,187,253,319,391,493,529}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_23_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 17 (insert 11 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,23,31}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_23_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 17 (insert 11 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,23,37,121,187,253,391}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_23_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 23 (insert 17 (insert 11 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,23,41,253}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_23_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 23 (insert 17 (insert 11 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,23}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_29_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 29 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 17 (insert 11 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,29,31}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_29_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 29 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 17 (insert 11 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,29,37,121,187,319}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_29_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 29 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 29 (insert 17 (insert 11 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,29,41}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_29_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 29 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 29 (insert 17 (insert 11 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,29}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_37_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 37 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 17 (insert 11 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,37,41,121,187}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_37_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 37 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 37 (insert 17 (insert 11 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_37_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 37 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 37 (insert 17 (insert 11 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,37,47}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_41_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 41 (insert 17 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 17 (insert 11 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_23_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,23,29,121,209,253,319,361,437,529,551,667,841,1331,2299,2783,3509,3971}) (t:=31) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 31, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_23_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,23,31,209}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_23_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,23,37}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_23_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,23,41,121,209,253,361,451}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_23_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,23,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_23_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 23 (insert 19 (insert 11 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,23,47,209}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_29_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 29 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 19 (insert 11 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,29,31}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_29_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 29 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 19 (insert 11 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,29,37}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_29_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 29 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 29 (insert 19 (insert 11 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,29,41,209,319,361}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_29_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 29 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 29 (insert 19 (insert 11 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,29,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_29_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 29 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 29 (insert 19 (insert 11 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,29,47}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_41_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 41 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 19 (insert 11 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,41,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_41_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 41 (insert 19 (insert 11 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 41 (insert 19 (insert 11 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,41,47}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_17_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 13 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17,19,23,221,247,299}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_17_19_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 17 (insert 13 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17,19,29}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_17_19_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 17 (insert 13 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17,31}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_23_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 23 (insert 19 (insert 17 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 19 (insert 17 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,23,29,361,391}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_23_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 23 (insert 19 (insert 17 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 19 (insert 17 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,23,31}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_23_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 23 (insert 19 (insert 17 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 19 (insert 17 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,23}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_29_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 29 (insert 19 (insert 17 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 19 (insert 17 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,29,31}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_29_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 29 (insert 19 (insert 17 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 19 (insert 17 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,29}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_11_13 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 13 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (insert 7 (∅:Finset ℕ)))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,13,49,77,91,121,143,169,343,539,637,1183}) (t:=19) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 19, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 11 (insert 7 (∅:Finset ℕ)))) → i.val=17 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 at choices
  rcases choices with rfl
  · exact two_7_11_13_17 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_11_17 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,17,49,77,119,121,187,289,343,539,833}) (t:=28) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 28, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))) → i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl
  · exact two_7_11_17_19 data ins remaining
  · exact two_7_11_17_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_11_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 11 (insert 7 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,19,49,77,121,133,209,343,361,539,847,931,1331,1463,2299,2401,2527,3773,3971,5929,6517,6859,9317,10241,14641,16093,17689}) (t:=29) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 29, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 11 (insert 7 (∅:Finset ℕ)))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact two_7_11_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_11_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 11 (insert 7 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,23,49,77,161,253,343}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_11_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 11 (insert 7 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,29}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_13_17 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 17 (insert 13 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 7 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,13,17,49,119}) (t:=18) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_13_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 13 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (insert 7 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,13,19,49}) (t:=20) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_17_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 17 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 7 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,17,19,49,119,133,289,323,343,361}) (t:=25) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 7 (∅:Finset ℕ)))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact two_7_17_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_17_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 17 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 7 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,17,23}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 7 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,19,23,49}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_17 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,121,143,169,187,221,289,1331,1573,1859,2057,2197}) (t:=37) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 37, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact two_11_13_17_19 data ins remaining
  · exact two_11_13_17_23 data ins remaining
  · exact two_11_13_17_29 data ins remaining
  · exact two_11_13_17_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,19,121,143,169,209,247,361,1331,1573,1859,2197,2299,2717,3211,3971,4693,6859}) (t:=39) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 39, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))) → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact two_11_13_19_23 data ins remaining
  · exact two_11_13_19_29 data ins remaining
  · exact two_11_13_19_31 data ins remaining
  · exact two_11_13_19_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (insert 11 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,23,121,143,169,253,299,529,1331,1573,1859}) (t:=27) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 27, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 13 (insert 11 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 13 (insert 11 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,29,143}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 13 (insert 11 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,121,187,209,289,323,361,1331,2057,2299,3179,3553,3971,4913,5491,6137,6859,14641}) (t:=112) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 112, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))) → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 ∨ i.val=89 ∨ i.val=97 ∨ i.val=101 ∨ i.val=103 ∨ i.val=107 ∨ i.val=109 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 ∨ p=89 ∨ p=97 ∨ p=101 ∨ p=103 ∨ p=107 ∨ p=109 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_11_17_19_23 data ins remaining
  · exact two_11_17_19_29 data ins remaining
  · exact two_11_17_19_31 data ins remaining
  · exact two_11_17_19_37 data ins remaining
  · exact two_11_17_19_41 data ins remaining
  · exact two_11_17_19_43 data ins remaining
  · exact two_11_17_19_47 data ins remaining
  · exact two_11_17_19_53 data ins remaining
  · exact two_11_17_19_59 data ins remaining
  · exact two_11_17_19_61 data ins remaining
  · exact two_11_17_19_67 data ins remaining
  · exact two_11_17_19_71 data ins remaining
  · exact two_11_17_19_73 data ins remaining
  · exact two_11_17_19_79 data ins remaining
  · exact two_11_17_19_83 data ins remaining
  · exact two_11_17_19_89 data ins remaining
  · exact two_11_17_19_97 data ins remaining
  · exact two_11_17_19_101 data ins remaining
  · exact two_11_17_19_103 data ins remaining
  · exact two_11_17_19_107 data ins remaining
  · exact two_11_17_19_109 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,23,121,187,253,289,391,529,1331,2057,2783,3179}) (t:=46) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 46, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))) → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact two_11_17_23_29 data ins remaining
  · exact two_11_17_23_31 data ins remaining
  · exact two_11_17_23_37 data ins remaining
  · exact two_11_17_23_41 data ins remaining
  · exact two_11_17_23_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 11 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,29,121,187,289,319,493,841,1331,2057,3179,3509}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 44, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 17 (insert 11 (∅:Finset ℕ)))) → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact two_11_17_29_31 data ins remaining
  · exact two_11_17_29_37 data ins remaining
  · exact two_11_17_29_41 data ins remaining
  · exact two_11_17_29_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 11 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,31,121,187,289,341,527,961,1331}) (t:=33) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 33, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 17 (insert 11 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 17 (insert 11 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,37,121,187,289,407,629,1331,1369,2057,3179}) (t:=49) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 49, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 17 (insert 11 (∅:Finset ℕ)))) → i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl
  · exact two_11_17_37_41 data ins remaining
  · exact two_11_17_37_43 data ins remaining
  · exact two_11_17_37_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 17 (insert 11 (∅:Finset ℕ)))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,41,121,187,289,451,697,1331,1681,2057,3179}) (t:=47) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 47, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 17 (insert 11 (∅:Finset ℕ)))) → i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 at choices
  rcases choices with rfl
  · exact two_11_17_41_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 17 (insert 11 (∅:Finset ℕ)))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 17 (insert 11 (∅:Finset ℕ)))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,47,187}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17_53 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 53 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 17 (insert 11 (∅:Finset ℕ)))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,53}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,23,121,209,253,361,437,529,1331,2299,2783,3971,4807,5819,6859,8303}) (t:=52) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 52, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))) → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_11_19_23_29 data ins remaining
  · exact two_11_19_23_31 data ins remaining
  · exact two_11_19_23_37 data ins remaining
  · exact two_11_19_23_41 data ins remaining
  · exact two_11_19_23_43 data ins remaining
  · exact two_11_19_23_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 11 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,29,121,209,319,361,551,841,1331,2299,3509,3971,6061,6859,9251,10469}) (t:=49) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 49, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 19 (insert 11 (∅:Finset ℕ)))) → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact two_11_19_29_31 data ins remaining
  · exact two_11_19_29_37 data ins remaining
  · exact two_11_19_29_41 data ins remaining
  · exact two_11_19_29_43 data ins remaining
  · exact two_11_19_29_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 11 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,31,121,209,341,361,589,961,1331,2299,3751,3971,6479,6859,10571}) (t:=35) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 35, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 19 (insert 11 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 19 (insert 11 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,37,121,209,361,407}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 19 (insert 11 (∅:Finset ℕ)))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,41,121,209,361,451,779,1331,1681,2299,3971,6859}) (t:=53) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 53, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 19 (insert 11 (∅:Finset ℕ)))) → i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl
  · exact two_11_19_41_43 data ins remaining
  · exact two_11_19_41_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 19 (insert 11 (∅:Finset ℕ)))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,43}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 19 (insert 11 (∅:Finset ℕ)))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,47,121,209,361,517,893,1331,2209,3971}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_53 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 53 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 19 (insert 11 (∅:Finset ℕ)))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,53,121,209,361,583}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_59 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 59 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 19 (insert 11 (∅:Finset ℕ)))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,59}) (t:=60) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19_61 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 61 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 19 (insert 11 (∅:Finset ℕ)))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,61}) (t:=62) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_23_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 23 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 11 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,23,29,121,253,319,529,667}) (t:=31) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 31, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 23 (insert 11 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_23_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 23 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 11 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,23,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_23_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 23 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 11 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,23,37}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_23_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 23 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 23 (insert 11 (∅:Finset ℕ)))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,23,41}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_29_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 29 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 11 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,29,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_29_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 29 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 11 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,29,37}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_37_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 37 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 11 (∅:Finset ℕ)))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,37,41}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_17_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 17 (insert 13 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17,19,169,221,247,289,323,361,2197,2873,3211,3757,4199,4693,4913,5491,6137,6859}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 32, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))) → i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl
  · exact two_13_17_19_23 data ins remaining
  · exact two_13_17_19_29 data ins remaining
  · exact two_13_17_19_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_17_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 17 (insert 13 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 13 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17,23,169,221,299,391}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_17_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 17 (insert 13 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 13 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17,29}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (insert 13 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 13 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,19,23,169,247,299,361,437,529}) (t:=25) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 13 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_19_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 19 (insert 13 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 13 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,19,29}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_19_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 19 (insert 13 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 13 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,23,289,323,361,391,437,529,4913,5491,6137,6647,6859,7429,8993}) (t:=41) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 41, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 17 (∅:Finset ℕ)))) → i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl
  · exact two_17_19_23_29 data ins remaining
  · exact two_17_19_23_31 data ins remaining
  · exact two_17_19_23_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 19 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 17 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,29,289,323,361,493,551,841,4913,5491,6137,6859,8381,9367,10469}) (t:=39) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 39, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 19 (insert 17 (∅:Finset ℕ)))) → i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl
  · exact two_17_19_29_31 data ins remaining
  · exact two_17_19_29_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 19 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 17 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,31,323,361}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 19 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 19 (insert 17 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,37}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 19 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 19 (insert 17 (∅:Finset ℕ)))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,41,289,323,361,697,779}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 19 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 19 (insert 17 (∅:Finset ℕ)))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,43}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 19 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 19 (insert 17 (∅:Finset ℕ)))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,47}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_23_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 23 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 17 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,23,29}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_23_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 23 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 17 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,23}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_29_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 29 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 17 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,29}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19_23_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 23 (insert 19 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 19 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,23,29,361,529,667}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19_23_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 23 (insert 19 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 19 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={23,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19_23_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 23 (insert 19 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 19 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,23}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19_29_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 29 (insert 19 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 19 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={29,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19_29_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 29 (insert 19 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 19 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,29}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_11 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 11 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 11 (insert 7 (∅:Finset ℕ))),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,49,77,121,343,539}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 30, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (insert 7 (∅:Finset ℕ))) → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact two_7_11_13 data ins remaining
  · exact two_7_11_17 data ins remaining
  · exact two_7_11_19 data ins remaining
  · exact two_7_11_23 data ins remaining
  · exact two_7_11_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_13 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 13 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 13 (insert 7 (∅:Finset ℕ))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,13,49,91,169,343,637}) (t:=20) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 20, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 7 (∅:Finset ℕ))) → i.val=17 ∨ i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 at choices
  rcases choices with rfl|rfl
  · exact two_7_13_17 data ins remaining
  · exact two_7_13_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_17 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 17 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 7 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,17,49,119,289,343,833}) (t:=26) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 26, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 7 (∅:Finset ℕ))) → i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl
  · exact two_7_17_19 data ins remaining
  · exact two_7_17_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 7 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,19,49,133,343}) (t:=28) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 28, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 7 (∅:Finset ℕ))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact two_7_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 7 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,23,49}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_13 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 13 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (∅:Finset ℕ))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,121,143,169,1573,1859}) (t:=36) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 36, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 11 (∅:Finset ℕ))) → i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact two_11_13_17 data ins remaining
  · exact two_11_13_19 data ins remaining
  · exact two_11_13_23 data ins remaining
  · exact two_11_13_29 data ins remaining
  · exact two_11_13_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_17 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 17 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,121,187,289,1331,2057}) (t:=59) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 59, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 11 (∅:Finset ℕ))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_11_17_19 data ins remaining
  · exact two_11_17_23 data ins remaining
  · exact two_11_17_29 data ins remaining
  · exact two_11_17_31 data ins remaining
  · exact two_11_17_37 data ins remaining
  · exact two_11_17_41 data ins remaining
  · exact two_11_17_43 data ins remaining
  · exact two_11_17_47 data ins remaining
  · exact two_11_17_53 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 11 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,121,209,361,1331,3971}) (t:=65) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 65, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 11 (∅:Finset ℕ))) → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_11_19_23 data ins remaining
  · exact two_11_19_29 data ins remaining
  · exact two_11_19_31 data ins remaining
  · exact two_11_19_37 data ins remaining
  · exact two_11_19_41 data ins remaining
  · exact two_11_19_43 data ins remaining
  · exact two_11_19_47 data ins remaining
  · exact two_11_19_53 data ins remaining
  · exact two_11_19_59 data ins remaining
  · exact two_11_19_61 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 11 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,23,121,253,529}) (t:=42) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 42, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 11 (∅:Finset ℕ))) → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact two_11_23_29 data ins remaining
  · exact two_11_23_31 data ins remaining
  · exact two_11_23_37 data ins remaining
  · exact two_11_23_41 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 29 (insert 11 (∅:Finset ℕ))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,29,121,319,841,1331,3509,9251}) (t:=40) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 40, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 11 (∅:Finset ℕ))) → i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl
  · exact two_11_29_31 data ins remaining
  · exact two_11_29_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 31 (insert 11 (∅:Finset ℕ))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,31,121,341,961,1331}) (t:=33) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 33, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 11 (∅:Finset ℕ))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 37 (insert 11 (∅:Finset ℕ))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,37,121,407,1331,1369}) (t:=43) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 43, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 11 (∅:Finset ℕ))) → i.val=41 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 at choices
  rcases choices with rfl
  · exact two_11_37_41 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 41 (insert 11 (∅:Finset ℕ))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,41,121,451,1331}) (t:=42) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 43 (insert 11 (∅:Finset ℕ))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11}) (t:=44) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11_47 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 47 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 47 (insert 11 (∅:Finset ℕ))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,47}) (t:=48) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_17 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 17 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17,169,221,289,2197,2873,3757,4913}) (t:=31) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 31, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (∅:Finset ℕ))) → i.val=19 ∨ i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl|rfl
  · exact two_13_17_19 data ins remaining
  · exact two_13_17_23 data ins remaining
  · exact two_13_17_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,19,169,247,361,2197}) (t:=33) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 33, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 13 (∅:Finset ℕ))) → i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl
  · exact two_13_19_23 data ins remaining
  · exact two_13_19_29 data ins remaining
  · exact two_13_19_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,23,169,299,529}) (t:=26) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 26, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 13 (∅:Finset ℕ))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 29 (insert 13 (∅:Finset ℕ))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,29}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 31 (insert 13 (∅:Finset ℕ))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19,289,323,361}) (t:=53) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 53, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (∅:Finset ℕ))) → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_17_19_23 data ins remaining
  · exact two_17_19_29 data ins remaining
  · exact two_17_19_31 data ins remaining
  · exact two_17_19_37 data ins remaining
  · exact two_17_19_41 data ins remaining
  · exact two_17_19_43 data ins remaining
  · exact two_17_19_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,23,391,529}) (t:=36) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 36, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (∅:Finset ℕ))) → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact two_17_23_29 data ins remaining
  · exact two_17_23_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (∅:Finset ℕ))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,29,493,841}) (t:=35) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 35, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 17 (∅:Finset ℕ))) → i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 at choices
  rcases choices with rfl
  · exact two_17_29_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (∅:Finset ℕ))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,31}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 37 (insert 17 (∅:Finset ℕ))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,37}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 41 (insert 17 (∅:Finset ℕ))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,41}) (t:=42) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (insert 19 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,23,361,529}) (t:=40) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 40, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (∅:Finset ℕ))) → i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl
  · exact two_19_23_29 data ins remaining
  · exact two_19_23_31 data ins remaining
  · exact two_19_23_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 19 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (∅:Finset ℕ))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,29,361,551,841}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 38, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 19 (∅:Finset ℕ))) → i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl
  · exact two_19_29_31 data ins remaining
  · exact two_19_29_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 19 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (∅:Finset ℕ))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,31,361}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (insert 19 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 37 (insert 19 (∅:Finset ℕ))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,37}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19_41 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 41 (insert 19 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 41 (insert 19 (∅:Finset ℕ))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,41}) (t:=42) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19_43 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 43 (insert 19 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 43 (insert 19 (∅:Finset ℕ))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,43}) (t:=44) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_23_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (insert 23 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (∅:Finset ℕ))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={23,29}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_23_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 23 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (∅:Finset ℕ))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={23}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_29_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (insert 29 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (∅:Finset ℕ))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={29}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_7 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 7 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 7 (∅:Finset ℕ)),8≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,49,343}) (t:=28) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 28, 8 ≤ i.val → i.val.Prime → i.val∉(insert 7 (∅:Finset ℕ)) → i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact two_7_11 data ins remaining
  · exact two_7_13 data ins remaining
  · exact two_7_17 data ins remaining
  · exact two_7_19 data ins remaining
  · exact two_7_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_11 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 11 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 11 (∅:Finset ℕ)),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,121}) (t:=50) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 50, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (∅:Finset ℕ)) → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_11_13 data ins remaining
  · exact two_11_17 data ins remaining
  · exact two_11_19 data ins remaining
  · exact two_11_23 data ins remaining
  · exact two_11_29 data ins remaining
  · exact two_11_31 data ins remaining
  · exact two_11_37 data ins remaining
  · exact two_11_41 data ins remaining
  · exact two_11_43 data ins remaining
  · exact two_11_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_13 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 13 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 13 (∅:Finset ℕ)),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,169}) (t:=32) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 32, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (∅:Finset ℕ)) → i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact two_13_17 data ins remaining
  · exact two_13_19 data ins remaining
  · exact two_13_23 data ins remaining
  · exact two_13_29 data ins remaining
  · exact two_13_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_17 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 17 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 17 (∅:Finset ℕ)),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,289}) (t:=43) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 43, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (∅:Finset ℕ)) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_17_19 data ins remaining
  · exact two_17_23 data ins remaining
  · exact two_17_29 data ins remaining
  · exact two_17_31 data ins remaining
  · exact two_17_37 data ins remaining
  · exact two_17_41 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_19 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 19 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 19 (∅:Finset ℕ)),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19,361}) (t:=47) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 47, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (∅:Finset ℕ)) → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_19_23 data ins remaining
  · exact two_19_29 data ins remaining
  · exact two_19_31 data ins remaining
  · exact two_19_37 data ins remaining
  · exact two_19_41 data ins remaining
  · exact two_19_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_23 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 23 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 23 (∅:Finset ℕ)),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={23}) (t:=36) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 36, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (∅:Finset ℕ)) → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact two_23_29 data ins remaining
  · exact two_23_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_29 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 29 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 29 (∅:Finset ℕ)),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={29}) (t:=35) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 35, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (∅:Finset ℕ)) → i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 at choices
  rcases choices with rfl
  · exact two_29_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_31 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 31 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 31 (∅:Finset ℕ)),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={31}) (t:=32) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_37 {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (insert 37 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 37 (∅:Finset ℕ)),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={37}) (t:=38) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem two {S : Finset ℕ} (data : BoxData S 5 (52900000/100000000))
    (sub : (∅:Finset ℕ)⊆S) (lower : ∀r∈S \ (∅:Finset ℕ),7≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:=∅) (t:=41) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 41, 7 ≤ i.val → i.val.Prime → i.val∉(∅:Finset ℕ) → i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_7 data ins remaining
  · exact two_11 data ins remaining
  · exact two_13 data ins remaining
  · exact two_17 data ins remaining
  · exact two_19 data ins remaining
  · exact two_23 data ins remaining
  · exact two_29 data ins remaining
  · exact two_31 data ins remaining
  · exact two_37 data ins remaining

end FreiMass

/-! Valuation and incidence bounds at five for the six-prime cover. -/

namespace FreiMass
open Finset

theorem five_hits_weight (B S : Finset ℕ) (hc : B.card≤2)
    (hb : ∀q∈B,q.Prime ∧ q%3=1 ∧ 5∣q+1) :
    (∑q∈B,sixWeight S q) ≤ 1/19+4269/100000+2/78 := by
  classical
  have outside {q : ℕ} (hq : q∈B) (ne : q≠19) : sixWeight S q ≤ 2/78 := by
    obtain ⟨pr,h3,hd⟩ := hb q hq
    have tab : ∀i : Fin 79, i.val.Prime → i.val%3=1 → 5∣i.val+1 → i.val=19 := by decide +kernel
    have lo : 79≤q := by by_contra! h; exact ne (tab ⟨q,h⟩ pr h3 hd)
    have base := (six_le S q).trans (weight_basic pr.two_le).2
    unfold geo at base
    apply base.trans
    have q' : (79:ℚ)≤q := by exact_mod_cast lo
    rw [div_le_div_iff₀ (by linarith : (0:ℚ)<q-1) (by norm_num : (0:ℚ)<78)]
    linarith
  by_cases mem : 19∈B
  · have card := Finset.card_erase_of_mem mem
    have small : ((B.erase 19).card:ℚ) ≤ 1 := by exact_mod_cast (show (B.erase 19).card≤1 by omega)
    have each := Finset.sum_le_sum (s:=B.erase 19) (f:=sixWeight S) (g:=fun _=>(2/78:ℚ)) (fun p hp=>outside (mem_erase.mp hp).2 (mem_erase.mp hp).1)
    rw [←Finset.add_sum_erase B _ mem]
    have v : sixWeight S 19 = 1/19+4269/100000 := by norm_num [sixWeight,inv,w]
    simp only [Finset.sum_const,nsmul_eq_mul] at each
    linarith
  · have each := Finset.sum_le_sum (s:=B) (f:=sixWeight S) (g:=fun _=>(2/78:ℚ)) (fun p hp=>outside hp (fun e=>mem (e ▸ hp)))
    simp only [Finset.sum_const,nsmul_eq_mul] at each
    have card : (B.card:ℚ)≤2 := by exact_mod_cast hc
    linarith

theorem three_finish
    (no5 : ∀ {S : Finset ℕ}, BoxData S 6 (69000000/100000000) → (∅ : Finset ℕ)⊆S → (∀r∈S \ ∅,7≤r) → False)
    (big5 : ∀ {S : Finset ℕ}, BoxData S 6 (72840000/100000000) → (∅ : Finset ℕ)⊆S → (∀r∈S \ ∅,5≤r) → False)
    (sm5 : ∀ {S : Finset ℕ}, BoxData S 5 (52900000/100000000) → (∅ : Finset ℕ)⊆S → (∀r∈S \ ∅,7≤r) → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2.H3 := by
  classical
  refine ⟨19,?_⟩
  intro n hn h3 S hS card
  by_contra! ha
  obtain ⟨R,hr,hd,mass⟩ := six_evidence n S hn h3 hS (by omega)
  let v (p : ℕ) := (1:ℚ)/(p:ℚ)^n.factorization p
  change 69/100 < (∑q∈R,sixWeight S q)+∑p∈S,v p at mass
  have large (p : ℕ) (hp : p∈S) : p.Prime ∧ 5≤p := by
    obtain ⟨pr,ne,sq⟩ := (hS p).1 hp
    have n3 : p≠3 := by rintro rfl; exact h3 ((by decide : 3∣3^2).trans sq)
    refine ⟨pr,?_⟩
    by_contra! h
    interval_cases p <;> norm_num at *
  have seven {p : ℕ} (hp : p∈S) (ne : p≠5) : 7≤p := by
    obtain ⟨pr,l⟩ := large p hp
    by_contra! hh
    have h6 : p=6 := by omega
    subst p
    norm_num at pr
  have costs {p : ℕ} (hp : p∈S) : v p≤repeatCost p := by
    have exp := (((hS p).1 hp).1.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS p).1 hp).2.2
    have lo : (5:ℚ)≤p := by exact_mod_cast (large p hp).2
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < (p:ℚ)^2)
    exact pow_le_pow_right₀ (by linarith) exp
  have short (q : ℕ) (hq : q∈R) : q.Prime ∧ q%3=1 ∧ q∉S :=
    ⟨(hr q hq).1,(hr q hq).2.1,(hr q hq).2.2.1⟩
  by_cases m5 : 5∈S
  · let T := S.erase 5
    have ts : T⊆S := Finset.erase_subset _ _
    have splitV := Finset.add_sum_erase S v m5
    have splitC := Finset.add_sum_erase S repeatCost m5
    have sumT : (∑p∈T,v p) ≤ ∑p∈T,repeatCost p := Finset.sum_le_sum (fun _ hp=>costs (ts hp))
    change v 5 + (∑p∈T,v p) = _ at splitV
    change repeatCost 5 + (∑p∈T,repeatCost p) = _ at splitC
    have mem : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,(by decide : 5∣5^2).trans ((hS 5).1 m5).2.2,hn.2.ne'⟩
    have ev := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_none hn hS h3).2.2.2.1 5 mem (by decide)
    have exp := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 5).1 m5).2.2
    by_cases e2 : n.factorization 5=2
    · let B := R.filter (fun q=>5∣q+1)
      let U := R.filter (fun q=>¬5∣q+1)
      have split := Finset.sum_filter_add_sum_filter_not R (fun q=>5∣q+1) (sixWeight S)
      change (∑q∈B,sixWeight S q)+(∑q∈U,sixWeight S q)=_ at split
      have subB : B ⊆ FreiLabels.hits n 5 := by
        intro q hq
        obtain ⟨hm,dv⟩ := Finset.mem_filter.mp hq
        obtain ⟨_,_,_,pf,one,ne⟩ := hr q hm
        exact Finset.mem_filter.mpr ⟨pf,ne,one,dv⟩
      have count := FreiLabels.incidence_balance hn (by decide : Nat.Prime 5) (by decide) mem (show 5∉FreiLabels.hits n 5 by simp [FreiLabels.hits,e2])
      have bc := Finset.card_le_card subB
      have bound := five_hits_weight B S (by omega) (by
        intro q hq
        obtain ⟨m,dv⟩ := Finset.mem_filter.mp hq
        exact ⟨(hr q m).1,(hr q m).2.1,dv⟩)
      have gain := Finset.sum_le_sum (s:=U) (fun q _=>six_mono ts q)
      have val : v 5=1/25 := by norm_num [v,e2]
      apply sm5 (S:=T) _ (Finset.empty_subset _) (fun r h=>seven (ts (Finset.mem_sdiff.mp h).1) (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1)
      refine ⟨fun p hp=>large p (ts hp),?_,U,?_,?_,?_⟩
      · dsimp [T]; rw [Finset.card_erase_of_mem m5,card]
      · intro q hq
        have hm := (Finset.mem_filter.mp hq).1
        exact ⟨(hr q hm).1,(hr q hm).2.1,fun h=>(short q hm).2.2 (ts h)⟩
      · intro q hq p pr dv
        obtain ⟨hm,ne⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_erase.mpr ⟨fun eq=>ne (eq ▸ dv.trans (Nat.ordCompl_dvd (q+1) 2)),hd q hm p pr dv⟩
      · linarith
    · have four : 4≤n.factorization 5 := by omega
      have val : v 5 ≤ 1/625 := by
        have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) four
        change 1/(5:ℚ)^n.factorization 5 ≤ _
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℚ)<625)
        norm_num at h
        exact h
      have rc : repeatCost 5=1/25 := by norm_num [repeatCost]
      apply big5 (S:=S) _ (Finset.empty_subset _) (fun r h=>(large r (Finset.mem_sdiff.mp h).1).2)
      exact ⟨large,card,R,short,hd,by linarith⟩
  · apply no5 (S:=S) _ (Finset.empty_subset _) (fun r h=>seven (Finset.mem_sdiff.mp h).1 (fun e=>m5 (e ▸ (Finset.mem_sdiff.mp h).1)))
    have sum := Finset.sum_le_sum (s:=S) (f:=v) (g:=repeatCost) (fun _ hp=>costs hp)
    exact ⟨large,card,R,short,hd,by linarith⟩
end FreiMass

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2.H3 :=
  FreiMass.three_finish FreiMass.absent FreiMass.four FreiMass.two
