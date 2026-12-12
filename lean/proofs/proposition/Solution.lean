-- trureturing-ref: e8102a42be70a5db8b230836ace855fc185cd64b
import Target
import D5.S1.Recurrence.Invariants.HannaA378258ModSix

open PowerSeries
open D5.S1.Recurrence.Invariants
open D5.S1.Recurrence.Invariants.HannaHalfIterateCubicModThree (half_unique)
open D5.S1.Recurrence.Residue.CompositionalSquareDyadicDenominators (coeff_subst_sum)

private theorem hannaComp_eq_subst {f g : PowerSeries ℚ} (hg : constantCoeff g = 0) :
    hannaComp f g = f.subst g := by
  ext n
  simp only [hannaComp, coeff_mk, coeff_subst_sum hg]

private theorem smaller_quadratic_injective {R : Type*} [CommRing R] [NoZeroDivisors R]
    [Nontrivial R] {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (heq : f - f ^ 2 = g - g ^ 2) : f = g := by
  have hn : 1 - f - g ≠ 0 := by
    intro h
    have h0 := congrArg constantCoeff h
    simp [hf, hg] at h0
  have hprod : (f - g) * (1 - f - g) = 0 := by
    linear_combination heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hn)

private theorem normalized_compositions {R : Type*} [CommRing R]
    (c : R) {f : PowerSeries R} (hf0 : constantCoeff f = 0)
    (hf1 : coeff 1 f = 1) (h : (f - C c * f ^ 2).subst (f - f ^ 2) = X) :
    let b := f - C c * f ^ 2
    let v := f.subst b
    constantCoeff b = 0 ∧ coeff 1 b = 1 ∧ (f - f ^ 2).subst b = X ∧
      constantCoeff v = 0 ∧ v - v ^ 2 = X ∧ b.subst b = v - C c * v ^ 2 := by
  dsimp only
  have hb0 : constantCoeff (f - C c * f ^ 2) = 0 := by simp [hf0]
  have hb1 : coeff 1 (f - C c * f ^ 2) = 1 := by
    simp [coeff_C_mul, coeff_one_pow, hf0, hf1]
  have hb : HasSubst (f - C c * f ^ 2) := .of_constantCoeff_zero hb0
  have hu : HasSubst (f - f ^ 2) := .of_constantCoeff_zero (show constantCoeff (f - f ^ 2) = 0 by simp [hf0])
  have humm := subst_eq_X_of_subst_eq_X _ hb0 (hb1 ▸ isUnit_one) hu h
  refine ⟨hb0, hb1, humm, constantCoeff_subst_eq_zero hb0 f hf0, ?_, ?_⟩
  · simpa only [subst_sub hb, subst_pow hb] using humm
  · simp only [subst_sub hb, subst_mul hb, subst_pow hb, subst_C]
    rfl

private theorem normalized_unique {R : Type*} [CommRing R] [NoZeroDivisors R]
    [Nontrivial R] (c : R) (htwo : (2 : R) ≠ 0)
    {f g : PowerSeries R}
    (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1)
    (hf : (f - C c * f ^ 2).subst (f - f ^ 2) = X)
    (hg : (g - C c * g ^ 2).subst (g - g ^ 2) = X) : f = g := by
  let b := f - C c * f ^ 2
  let b' := g - C c * g ^ 2
  have hbf := normalized_compositions c hf0 hf1 hf
  have hbg := normalized_compositions c hg0 hg1 hg
  change constantCoeff b = 0 ∧ coeff 1 b = 1 ∧ (f - f ^ 2).subst b = X ∧
    constantCoeff (f.subst b) = 0 ∧ f.subst b - (f.subst b) ^ 2 = X ∧
      b.subst b = f.subst b - C c * (f.subst b) ^ 2 at hbf
  change constantCoeff b' = 0 ∧ coeff 1 b' = 1 ∧ (g - g ^ 2).subst b' = X ∧
    constantCoeff (g.subst b') = 0 ∧ g.subst b' - (g.subst b') ^ 2 = X ∧
      b'.subst b' = g.subst b' - C c * (g.subst b') ^ 2 at hbg
  obtain ⟨hb0, hb1, _, hv0, hv, hs⟩ := hbf
  obtain ⟨hb0', hb1', _, hv0', hv', hs'⟩ := hbg
  have hV := smaller_quadratic_injective hv0 hv0' (hv.trans hv'.symm)
  have hB := half_unique htwo hb0 hb0' hb1 hb1' hs (by rw [hs', hV])
  change b.subst (f - f ^ 2) = X at hf
  change b'.subst (g - g ^ 2) = X at hg
  rw [← hB] at hg
  have hfsub : HasSubst (f - f ^ 2) := .of_constantCoeff_zero (show constantCoeff (f - f ^ 2) = 0 by simp [hf0])
  have hgsub : HasSubst (g - g ^ 2) := .of_constantCoeff_zero (show constantCoeff (g - g ^ 2) = 0 by simp [hg0])
  apply smaller_quadratic_injective hf0 hg0
  exact (eq_substInvOfIsUnit_of_subst_eq_X b hb0 (hb1 ▸ isUnit_one) hfsub hf).trans
    (eq_substInvOfIsUnit_of_subst_eq_X b hb0 (hb1 ▸ isUnit_one) hgsub hg).symm

private theorem system_to_upstream {A B : PowerSeries ℚ} (h : hannaSystem A B) :
    HannaA378258SquareRootParity.IsGF A := by
  obtain ⟨h0, h1, hpoly, hcomp⟩ := h
  exact ⟨h0, h1, B, hpoly, by rwa [hannaComp_eq_subst (by simp [h0])] at hcomp⟩

private theorem system_from_upstream {A : PowerSeries ℚ}
    (h : HannaA378258SquareRootParity.IsGF A) : ∃ B, hannaSystem A B := by
  obtain ⟨h0, h1, B, hpoly, hcomp⟩ := h
  exact ⟨B, h0, h1, hpoly, by rwa [hannaComp_eq_subst (by simp [h0])]⟩

private theorem eliminated_system {A : PowerSeries ℚ}
    (h : HannaA378258SquareRootParity.IsGF A) :
    (A - 5 * A ^ 2).subst (A - A ^ 2) = X := by
  obtain ⟨_, _, B, hb, hcomp⟩ := h
  have heq : A - 5 * A ^ 2 = B := by linear_combination hb
  rwa [heq]

private theorem even_coeff_div_three (f : PowerSeries ℤ)
    (hf0 : constantCoeff f = 0) (hf1 : coeff 1 f = 1)
    (hf : (f - 5 * f ^ 2).subst (f - f ^ 2) = X)
    (n : ℕ) (hn : Even n) : 3 ∣ coeff n f := by
  let hom := Int.castRingHom (ZMod 3)
  let a := f.map hom
  have ha0 : constantCoeff a = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [a, coeff_map, coeff_zero_eq_constantCoeff, hf0]
  have ha1 : coeff 1 a = 1 := by simp [a, coeff_map, hf1]
  have huf : constantCoeff (f - f ^ 2) = 0 := by simp [hf0]
  have he := congrArg (PowerSeries.map hom) hf
  have hmapSubst : PowerSeries.map hom ((f - 5 * f ^ 2).subst (f - f ^ 2)) =
      ((f - 5 * f ^ 2).map hom).subst ((f - f ^ 2).map hom) :=
    map_subst (.of_constantCoeff_zero huf) _
  rw [hmapSubst] at he
  have h5 : (5 : PowerSeries (ZMod 3)) = -1 := by
    calc
      (5 : PowerSeries (ZMod 3)) = C (5 : ZMod 3) := (map_ofNat _ 5).symm
      _ = -1 := by rw [show (5 : ZMod 3) = -1 by decide]; simp
  have ha : (a + a ^ 2).subst (a - a ^ 2) = X := by
    simpa [a, map_sub, map_mul, map_pow, map_ofNat, h5] using he
  let b : PowerSeries (ZMod 3) := -(a.subst (-X : PowerSeries (ZMod 3)))
  have hr0 : constantCoeff (-X : PowerSeries (ZMod 3)) = 0 := by simp
  have hr : HasSubst (-X : PowerSeries (ZMod 3)) := .of_constantCoeff_zero hr0
  have hb0 : constantCoeff b = 0 := by
    have hc : constantCoeff (a.subst (-X : PowerSeries (ZMod 3))) = 0 :=
      constantCoeff_subst_eq_zero hr0 a ha0
    simp only [b, map_neg, hc, neg_zero]
  have hrescale : a.subst (-X : PowerSeries (ZMod 3)) = rescale (-1 : ZMod 3) a := by
    simpa using (rescale_eq_subst (-1 : ZMod 3) a).symm
  have hb1 : coeff 1 b = 1 := by simp [b, hrescale, coeff_rescale, ha1]
  have hv0 : constantCoeff (a + a ^ 2) = 0 := by simp [ha0]
  have hv1 : coeff 1 (a + a ^ 2) = 1 := by simp [coeff_one_pow, ha0, ha1]
  have hu : HasSubst (a - a ^ 2) := .of_constantCoeff_zero (show constantCoeff (a - a ^ 2) = 0 by simp [ha0])
  have ha' := subst_eq_X_of_subst_eq_X _ hv0 (hv1 ▸ isUnit_one) hu ha
  have hba : b + b ^ 2 = -((a - a ^ 2).subst (-X : PowerSeries (ZMod 3))) := by
    dsimp [b]
    rw [subst_sub hr, subst_pow hr]
    ring
  have hbb : b - b ^ 2 = -((a + a ^ 2).subst (-X : PowerSeries (ZMod 3))) := by
    dsimp [b]
    rw [subst_add hr, subst_pow hr]
    ring
  have hs0 : constantCoeff (-((a + a ^ 2).subst (-X : PowerSeries (ZMod 3)))) = 0 := by
    rw [← hbb]
    simp [hb0]
  have hs : HasSubst (-((a + a ^ 2).subst (-X : PowerSeries (ZMod 3)))) :=
    .of_constantCoeff_zero hs0
  have hneg {u : PowerSeries (ZMod 3)} (h : HasSubst u) (v : PowerSeries (ZMod 3)) :
      (-v).subst u = -(v.subst u) := by
    simpa only [coe_substAlgHom] using map_neg (substAlgHom h) v
  have hb : (b + b ^ 2).subst (b - b ^ 2) = X := by
    rw [hba, hbb, hneg hs, subst_comp_subst_apply hr hs]
    rw [hneg hs, subst_X hs, neg_neg]
    rw [← subst_comp_subst_apply (.of_constantCoeff_zero hv0) hr, ha', subst_X hr, neg_neg]
  have normalize {g : PowerSeries (ZMod 3)} : g - C (-1 : ZMod 3) * g ^ 2 = g + g ^ 2 := by
    simp
  have hab : a = b := normalized_unique (-1) (by decide) ha0 hb0 ha1 hb1
    (by simpa only [normalize] using ha) (by simpa only [normalize] using hb)
  have hc := congrArg (coeff n) hab
  rw [show b = -(a.subst (-X : PowerSeries (ZMod 3))) from rfl, map_neg, hrescale,
    coeff_rescale, hn.neg_one_pow, one_mul] at hc
  have hz : coeff n a = 0 := by
    have ht : (2 : ZMod 3) * coeff n a = 0 := by linear_combination hc
    exact (mul_eq_zero.mp ht).resolve_left (by decide)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff n f) 3).mp
    (by simpa [a, coeff_map, hom] using hz)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A, hA⟩ := HannaA378258SquareRootParity.result.1
    obtain ⟨B, hB⟩ := system_from_upstream hA
    exact ⟨A, B, hB⟩
  · intro A B A' B' h h'
    exact normalized_unique (5 : ℚ) (by norm_num) h.1 h'.1 h.2.1 h'.2.1
      (by simpa only [map_ofNat] using eliminated_system (system_to_upstream h))
      (by simpa only [map_ofNat] using eliminated_system (system_to_upstream h'))
  · intro A B hAB
    have hA := system_to_upstream hAB
    have hz : ∀ n : ℕ, ∃ z : ℤ, coeff n A = (z : ℚ) ∧
        (1 ≤ n → (Odd z ↔ ∃ j : ℕ, n = 2 ^ j)) := by
      intro n
      by_cases hn : 1 ≤ n
      · obtain ⟨z, hz, hparity⟩ := HannaA378258SquareRootParity.result.2 A hA n hn
        exact ⟨z, hz, fun _ => hparity⟩
      · have hzero : n = 0 := by omega
        subst n
        exact ⟨0, by simpa [coeff_zero_eq_constantCoeff] using hA.1, by omega⟩
    choose a ha parity using hz
    let f : PowerSeries ℤ := mk a
    let hom := Int.castRingHom ℚ
    have hmap : f.map hom = A := by
      ext n
      simpa [f, coeff_map, hom] using (ha n).symm
    have hf0 : constantCoeff f = 0 := by
      have he := congrArg (coeff 0) hmap
      simp only [coeff_map, coeff_zero_eq_constantCoeff] at he
      change ((constantCoeff f : ℤ) : ℚ) = constantCoeff A at he
      rw [hA.1] at he
      exact_mod_cast he
    have hf1 : coeff 1 f = 1 := by
      have he := congrArg (coeff 1) hmap
      simp only [coeff_map, hA.2.1] at he
      change ((coeff 1 f : ℤ) : ℚ) = 1 at he
      exact_mod_cast he
    have hf : (f - 5 * f ^ 2).subst (f - f ^ 2) = X := by
      apply PowerSeries.map_injective hom (by exact Int.cast_injective)
      have hu : constantCoeff (f - f ^ 2) = 0 := by simp [hf0]
      have hmapSubst : PowerSeries.map hom ((f - 5 * f ^ 2).subst (f - f ^ 2)) =
          ((f - 5 * f ^ 2).map hom).subst ((f - f ^ 2).map hom) :=
        map_subst (.of_constantCoeff_zero hu) _
      rw [hmapSubst]
      simpa only [map_sub, map_mul, map_pow, map_ofNat, map_X, hmap] using eliminated_system hA
    refine ⟨a, ha, parity, ?_, ?_⟩
    · intro n hn he
      have hd : 3 ∣ a n := by
        simpa only [f, coeff_mk] using even_coeff_div_three f hf0 hf1 hf n he
      have hp := parity n (by omega)
      refine ⟨hd, ?_, ?_⟩
      · intro hn'
        have ho := hp.mpr hn'
        rw [Int.odd_iff] at ho
        omega
      · intro hn'
        have hno : ¬ Odd (a n) := fun ho => hn' (hp.mp ho)
        rw [Int.odd_iff] at hno
        omega
    · intro n hn
      obtain ⟨z, hzn, h1, h5⟩ := HannaA378258ModSix.result.2 A hA n hn
      have he : a n = z := Int.cast_injective ((ha n).symm.trans hzn)
      simpa only [he] using And.intro h1 h5
