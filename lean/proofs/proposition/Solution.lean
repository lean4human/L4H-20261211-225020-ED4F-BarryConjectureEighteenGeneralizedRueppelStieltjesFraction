import Mathlib
import Target

private lemma coeff_mul_eq_of_coeff_eq {K : Type} [CommRing K]
    {f₁ f₂ g₁ g₂ : PowerSeries K} {n : ℕ}
    (hf : ∀ i ≤ n, PowerSeries.coeff i f₁ = PowerSeries.coeff i f₂)
    (hg : ∀ i ≤ n, PowerSeries.coeff i g₁ = PowerSeries.coeff i g₂) :
    ∀ i ≤ n, PowerSeries.coeff i (f₁ * g₁) = PowerSeries.coeff i (f₂ * g₂) := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma coeff_eq_zero_of_mul_eq_zero {K : Type} [CommRing K]
    {f h : PowerSeries K} {n : ℕ}
    (hf0 : PowerSeries.constantCoeff f = 1)
    (hmul : ∀ i ≤ n, PowerSeries.coeff i (f * h) = 0) :
    ∀ i ≤ n, PowerSeries.coeff i h = 0 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h0 := hmul i hi
    rw [PowerSeries.coeff_mul] at h0
    have hmem : (0, i) ∈ Finset.HasAntidiagonal.antidiagonal i :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add i)
    rw [← Finset.add_sum_erase _ _ hmem] at h0
    have hrest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal i).erase (0, i),
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 h = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hne : p ≠ (0, i) := (Finset.mem_erase.mp hp).1
      have hsum : p.1 + p.2 = i :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hlt : p.2 < i := by
        by_contra hge
        have hp2 : p.2 = i := by omega
        have hp1 : p.1 = 0 := by omega
        exact hne (Prod.ext hp1 hp2)
      rw [ih p.2 hlt (by omega), mul_zero]
    rw [hrest, add_zero] at h0
    have hc0 : PowerSeries.coeff 0 f = 1 := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf0
    rw [hc0, one_mul] at h0
    exact h0

private lemma coeff_eq_of_mul_eq {K : Type} [CommRing K]
    {f₁ f₂ g₁ g₂ : PowerSeries K} {n : ℕ}
    (hf1 : PowerSeries.constantCoeff f₁ = 1)
    (hf : ∀ i ≤ n, PowerSeries.coeff i f₁ = PowerSeries.coeff i f₂)
    (hmul : ∀ i ≤ n, PowerSeries.coeff i (f₁ * g₁) = PowerSeries.coeff i (f₂ * g₂)) :
    ∀ i ≤ n, PowerSeries.coeff i g₁ = PowerSeries.coeff i g₂ := by
  have hdiff : ∀ i ≤ n, PowerSeries.coeff i (f₁ * (g₁ - g₂)) = 0 := by
    intro i hi
    have h1 : f₁ * (g₁ - g₂) = (f₁ * g₁ - f₂ * g₂) + (f₂ - f₁) * g₂ := by ring
    rw [h1, map_add, map_sub, hmul i hi, sub_self, zero_add]
    have hz : ∀ j ≤ n, PowerSeries.coeff j ((f₂ - f₁) * g₂) = PowerSeries.coeff j (0 * g₂) :=
      coeff_mul_eq_of_coeff_eq
        (fun j hj => by rw [map_sub, map_zero, hf j hj, sub_self])
        (fun j _ => rfl)
    rw [hz i hi, zero_mul, map_zero]
  have hzero := coeff_eq_zero_of_mul_eq_zero hf1 hdiff
  intro i hi
  have := hzero i hi
  rw [map_sub] at this
  exact sub_eq_zero.mp this

private lemma coeff_X_mul_eq {K : Type} [CommRing K]
    {f₁ f₂ : PowerSeries K} {n : ℕ}
    (hf : ∀ i ≤ n, PowerSeries.coeff i f₁ = PowerSeries.coeff i f₂) :
    ∀ i ≤ n + 1, PowerSeries.coeff i (PowerSeries.X * f₁) = PowerSeries.coeff i (PowerSeries.X * f₂) := by
  intro i hi
  cases i with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact hf m (by omega)

private noncomputable def cfStep {K : Type} [CommRing K] (a : K) (tail : PowerSeries K) : PowerSeries K :=
  PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X * tail) 1

private lemma constantCoeff_cfStep_denom {K : Type} [CommRing K] (a : K) (tail : PowerSeries K) :
    PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X * tail) = 1 := by
  simp [map_sub, map_mul, PowerSeries.constantCoeff_X]

private lemma cfStep_mul {K : Type} [CommRing K] (a : K) (tail : PowerSeries K) :
    cfStep a tail * (1 - PowerSeries.C a * PowerSeries.X * tail) = 1 := by
  unfold cfStep
  exact PowerSeries.invOfUnit_mul _ 1 (by simp [constantCoeff_cfStep_denom])

private lemma constantCoeff_cfStep {K : Type} [CommRing K] (a : K) (tail : PowerSeries K) :
    PowerSeries.constantCoeff (cfStep a tail) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (cfStep_mul a tail)
  rw [map_mul, constantCoeff_cfStep_denom, mul_one, map_one] at h
  exact h

private lemma coeff_cfStep_eq {K : Type} [CommRing K] (a : K)
    {t₁ t₂ : PowerSeries K} {n : ℕ}
    (ht : ∀ i ≤ n, PowerSeries.coeff i t₁ = PowerSeries.coeff i t₂) :
    ∀ i ≤ n + 1, PowerSeries.coeff i (cfStep a t₁) = PowerSeries.coeff i (cfStep a t₂) := by
  have hd : ∀ i ≤ n + 1,
      PowerSeries.coeff i (1 - PowerSeries.C a * PowerSeries.X * t₁) =
      PowerSeries.coeff i (1 - PowerSeries.C a * PowerSeries.X * t₂) := by
    intro i hi
    rw [map_sub, map_sub]
    congr 1
    have h1 : PowerSeries.C a * PowerSeries.X * t₁ = PowerSeries.C a * (PowerSeries.X * t₁) := by ring
    have h2 : PowerSeries.C a * PowerSeries.X * t₂ = PowerSeries.C a * (PowerSeries.X * t₂) := by ring
    rw [h1, h2]
    exact coeff_mul_eq_of_coeff_eq (fun _ _ => rfl) (coeff_X_mul_eq ht) i hi
  refine coeff_eq_of_mul_eq (constantCoeff_cfStep_denom a t₁) hd ?_
  intro i _
  rw [mul_comm (1 - _), cfStep_mul, mul_comm (1 - _), cfStep_mul]

private noncomputable def cfFin {K : Type} [CommRing K] (a : ℕ → K) : ℕ → ℕ → PowerSeries K
  | _, 0 => 1
  | j, d + 1 => cfStep (a j) (cfFin a (j + 1) d)

private lemma cfFin_eq_foldr {K : Type} [CommRing K] (a : ℕ → K) :
    ∀ (d j : ℕ), cfFin a j d = ((List.range d).map (j + ·)).foldr (fun idx tail => cfStep (a idx) tail) 1 := by
  intro d
  induction d with
  | zero =>
    intro j
    simp [cfFin]
  | succ d ih =>
    intro j
    have hrange : (List.range (d + 1)).map (j + ·) = j :: (List.range d).map ((j + 1) + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, add_zero, List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      dsimp
      omega
    rw [hrange, List.foldr_cons, cfFin, ih (j + 1)]

private lemma cfFin_zero_eq_foldr {K : Type} [CommRing K] (a : ℕ → K) (d : ℕ) :
    cfFin a 0 d = (List.range d).foldr (fun idx tail => cfStep (a idx) tail) 1 := by
  rw [cfFin_eq_foldr]
  have hmap : (List.range d).map (0 + ·) = List.range d := by
    simp
  rw [hmap]

private lemma constantCoeff_cfFin {K : Type} [CommRing K] (a : ℕ → K) (j d : ℕ) :
    PowerSeries.constantCoeff (cfFin a j d) = 1 := by
  cases d with
  | zero => simp [cfFin]
  | succ d => exact constantCoeff_cfStep _ _

private lemma cfFin_stable {K : Type} [CommRing K] (a : ℕ → K) :
    ∀ (d₁ d₂ j : ℕ), d₁ ≤ d₂ →
      ∀ i ≤ d₁, PowerSeries.coeff i (cfFin a j d₁) = PowerSeries.coeff i (cfFin a j d₂) := by
  intro d₁
  induction d₁ with
  | zero =>
    intro d₂ j _ i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_cfFin, constantCoeff_cfFin]
  | succ d₁ ih =>
    intro d₂ j hle i hi
    cases d₂ with
    | zero => omega
    | succ d₂ =>
      simp only [cfFin]
      exact coeff_cfStep_eq (a j) (ih d₂ (j + 1) (by omega)) i hi

private noncomputable def cfInf {K : Type} [CommRing K] (a : ℕ → K) (j : ℕ) : PowerSeries K :=
  PowerSeries.mk fun k => PowerSeries.coeff k (cfFin a j k)

private lemma coeff_cfInf_eq_cfFin {K : Type} [CommRing K] (a : ℕ → K)
    (j i d : ℕ) (hid : i ≤ d) :
    PowerSeries.coeff i (cfInf a j) = PowerSeries.coeff i (cfFin a j d) := by
  unfold cfInf
  rw [PowerSeries.coeff_mk]
  exact cfFin_stable a i d j hid i (le_refl i)

private lemma cfInf_eq {K : Type} [CommRing K] (a : ℕ → K) (j : ℕ) :
    cfInf a j = cfStep (a j) (cfInf a (j + 1)) := by
  ext k
  rw [coeff_cfInf_eq_cfFin a j k (k + 1) (Nat.le_succ k)]
  simp only [cfFin]
  exact coeff_cfStep_eq (a j)
    (fun i hi => (coeff_cfInf_eq_cfFin a (j + 1) i k hi).symm)
    k (Nat.le_succ k)

private lemma cfInf_mul {K : Type} [CommRing K] (a : ℕ → K) (j : ℕ) :
    cfInf a j * (1 - PowerSeries.C (a j) * PowerSeries.X * cfInf a (j + 1)) = 1 := by
  conv_lhs => rw [cfInf_eq a j]
  exact cfStep_mul (a j) (cfInf a (j + 1))

private lemma initial_contraction {K : Type} [CommRing K]
    (a : ℕ → K) (G : ℕ → PowerSeries K)
    (hG : ∀ j, G j * (1 - PowerSeries.C (a j) * PowerSeries.X * G (j + 1)) = 1)
    (hpair : ∀ m, a (2 * m + 1) = -a (2 * m)) :
    ∀ m, (G (2 * m) - 1) * (1 + PowerSeries.C (a (2 * m)) * PowerSeries.X ^ 1 * (G (2 * (m + 1)) - 1)) =
      PowerSeries.C (a (2 * m)) * PowerSeries.X ^ 1 := by
  intro m
  set U : PowerSeries K := PowerSeries.C (a (2 * m)) * PowerSeries.X
  have h1 : G (2 * m) * (1 - U * G (2 * m + 1)) = 1 := hG (2 * m)
  have h2 : G (2 * m + 1) * (1 + U * G (2 * (m + 1))) = 1 := by
    have h2' := hG (2 * m + 1)
    have hidx : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [hidx, hpair m, map_neg] at h2'
    simpa [U, sub_neg_eq_add, neg_mul] using h2'
  have h3 : (1 - U * G (2 * m + 1)) * (1 + U * G (2 * (m + 1))) =
      1 + U * (G (2 * (m + 1)) - 1) := by
    linear_combination -U * h2
  have h4 : G (2 * m) * (1 + U * (G (2 * (m + 1)) - 1)) = 1 + U * G (2 * (m + 1)) := by
    calc G (2 * m) * (1 + U * (G (2 * (m + 1)) - 1))
        = G (2 * m) * ((1 - U * G (2 * m + 1)) * (1 + U * G (2 * (m + 1)))) := by rw [h3]
      _ = (G (2 * m) * (1 - U * G (2 * m + 1))) * (1 + U * G (2 * (m + 1))) := by ring
      _ = 1 * (1 + U * G (2 * (m + 1))) := by rw [h1]
      _ = 1 + U * G (2 * (m + 1)) := one_mul _
  simp only [pow_one]
  linear_combination h4

private lemma unified_contraction {K : Type} [CommRing K]
    (s : ℕ) (hs : 1 ≤ s) (u : ℕ → K) (H : ℕ → PowerSeries K)
    (hH : ∀ m, H m * (1 + PowerSeries.C (u m) * PowerSeries.X ^ s * H (m + 1)) =
      PowerSeries.C (u m) * PowerSeries.X ^ s)
    (hpair : ∀ r, u (2 * r + 1) * u (2 * r + 2) = -(u (2 * r) * u (2 * r + 1))) :
    ∃ Kseq : ℕ → PowerSeries K,
      H 0 = PowerSeries.C (u 0) * PowerSeries.X ^ s * (1 - Kseq 0) ∧
      ∀ r, Kseq r * (1 + PowerSeries.C (u (2 * r) * u (2 * r + 1)) * PowerSeries.X ^ (2 * s) * Kseq (r + 1)) =
        PowerSeries.C (u (2 * r) * u (2 * r + 1)) * PowerSeries.X ^ (2 * s) := by
  let Y : ℕ → PowerSeries K := fun r =>
    PowerSeries.invOfUnit (1 + PowerSeries.C (u (2 * r)) * PowerSeries.X ^ s * H (2 * r + 1)) 1
  let Kseq : ℕ → PowerSeries K := fun r => 1 - Y r
  have hconst : ∀ r, PowerSeries.constantCoeff
      (1 + PowerSeries.C (u (2 * r)) * PowerSeries.X ^ s * H (2 * r + 1)) = 1 := by
    intro r
    have hX : PowerSeries.constantCoeff (PowerSeries.X ^ s : PowerSeries K) = 0 := by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    simp [map_add, map_mul, hX]
  have hY : ∀ r, Y r * (1 + PowerSeries.C (u (2 * r)) * PowerSeries.X ^ s * H (2 * r + 1)) = 1 := by
    intro r
    exact PowerSeries.invOfUnit_mul _ 1 (by simpa using hconst r)
  refine ⟨Kseq, ?_, ?_⟩
  · have hH0 := hH 0
    have hY0 := hY 0
    have hK0 : 1 - Kseq 0 = Y 0 := by simp [Kseq]
    rw [hK0]
    calc H 0 = H 0 * 1 := (mul_one _).symm
      _ = H 0 * ((1 + PowerSeries.C (u 0) * PowerSeries.X ^ s * H 1) * Y 0) := by
          rw [mul_comm _ (Y 0)]; simpa using congrArg (H 0 * ·) hY0.symm
      _ = (H 0 * (1 + PowerSeries.C (u 0) * PowerSeries.X ^ s * H 1)) * Y 0 := by ring
      _ = PowerSeries.C (u 0) * PowerSeries.X ^ s * Y 0 := by rw [hH0]
  · intro r
    set U0 : PowerSeries K := PowerSeries.C (u (2 * r)) * PowerSeries.X ^ s
    set U1 : PowerSeries K := PowerSeries.C (u (2 * r + 1)) * PowerSeries.X ^ s
    set U2 : PowerSeries K := PowerSeries.C (u (2 * r + 2)) * PowerSeries.X ^ s
    set V : PowerSeries K := PowerSeries.C (u (2 * r) * u (2 * r + 1)) * PowerSeries.X ^ (2 * s)
    have hU01 : U0 * U1 = V := by
      simp only [U0, U1, V, map_mul]
      rw [show 2 * s = s + s by omega, pow_add]
      ring
    have hU12 : U1 * U2 = -V := by
      simp only [U1, U2, V]
      have : PowerSeries.C (u (2 * r + 1)) * PowerSeries.C (u (2 * r + 2)) =
          -PowerSeries.C (u (2 * r) * u (2 * r + 1)) := by
        rw [← map_mul, hpair r, map_neg]
      rw [show 2 * s = s + s by omega, pow_add]
      linear_combination (PowerSeries.X ^ s * PowerSeries.X ^ s) * this
    have hH1 : H (2 * r + 1) * (1 + U1 * H (2 * r + 2)) = U1 := hH (2 * r + 1)
    have hH2 : H (2 * r + 2) * (1 + U2 * H (2 * r + 3)) = U2 := hH (2 * r + 2)
    have hYr : Y r * (1 + U0 * H (2 * r + 1)) = 1 := hY r
    have hYr1 : Y (r + 1) * (1 + U2 * H (2 * r + 3)) = 1 := by
      have hidx1 : 2 * (r + 1) = 2 * r + 2 := by omega
      have hidx2 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
      simpa [U2, hidx1, hidx2] using hY (r + 1)
    have hH2eq : H (2 * r + 2) = U2 * Y (r + 1) := by
      calc H (2 * r + 2) = H (2 * r + 2) * 1 := (mul_one _).symm
        _ = H (2 * r + 2) * ((1 + U2 * H (2 * r + 3)) * Y (r + 1)) := by
            rw [mul_comm _ (Y (r + 1)), hYr1]
        _ = (H (2 * r + 2) * (1 + U2 * H (2 * r + 3))) * Y (r + 1) := by ring
        _ = U2 * Y (r + 1) := by rw [hH2]
    have hStep1 : H (2 * r + 1) * (1 - V * Y (r + 1)) = U1 := by
      rw [hH2eq] at hH1
      have : 1 + U1 * (U2 * Y (r + 1)) = 1 - V * Y (r + 1) := by
        linear_combination Y (r + 1) * hU12
      rw [← this]
      exact hH1
    have hStep2 : U0 * H (2 * r + 1) * (1 - V * Y (r + 1)) = V := by
      calc U0 * H (2 * r + 1) * (1 - V * Y (r + 1))
          = U0 * (H (2 * r + 1) * (1 - V * Y (r + 1))) := by ring
        _ = U0 * U1 := by rw [hStep1]
        _ = V := hU01
    have hStep3 : (1 + U0 * H (2 * r + 1)) * (1 - V * Y (r + 1)) = 1 + V * Kseq (r + 1) := by
      simp only [Kseq]
      linear_combination hStep2
    have hStep4 : 1 - V * Y (r + 1) = Y r * (1 + V * Kseq (r + 1)) := by
      calc 1 - V * Y (r + 1) = 1 * (1 - V * Y (r + 1)) := (one_mul _).symm
        _ = (Y r * (1 + U0 * H (2 * r + 1))) * (1 - V * Y (r + 1)) := by rw [hYr]
        _ = Y r * ((1 + U0 * H (2 * r + 1)) * (1 - V * Y (r + 1))) := by ring
        _ = Y r * (1 + V * Kseq (r + 1)) := by rw [hStep3]
    simp only [Kseq] at hStep4 ⊢
    linear_combination hStep4

private lemma recur_unique {K : Type} [CommRing K]
    (s : ℕ) (hs : 1 ≤ s) (t : ℕ → K) (F₁ F₂ : ℕ → PowerSeries K)
    (h1 : ∀ r, F₁ r * (1 + PowerSeries.C (t r) * PowerSeries.X ^ s * F₁ (r + 1)) =
      PowerSeries.C (t r) * PowerSeries.X ^ s)
    (h2 : ∀ r, F₂ r * (1 + PowerSeries.C (t r) * PowerSeries.X ^ s * F₂ (r + 1)) =
      PowerSeries.C (t r) * PowerSeries.X ^ s) :
    ∀ r, F₁ r = F₂ r := by
  have hcoeff : ∀ k r, PowerSeries.coeff k (F₁ r) = PowerSeries.coeff k (F₂ r) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro r
      have hX : PowerSeries.constantCoeff (PowerSeries.X ^ s : PowerSeries K) = 0 := by
        rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
      have hconst1 : PowerSeries.constantCoeff
          (1 + PowerSeries.C (t r) * PowerSeries.X ^ s * F₁ (r + 1)) = 1 := by
        simp [map_add, map_mul, hX]
      have hdenom : ∀ i ≤ k,
          PowerSeries.coeff i (1 + PowerSeries.C (t r) * PowerSeries.X ^ s * F₁ (r + 1)) =
          PowerSeries.coeff i (1 + PowerSeries.C (t r) * PowerSeries.X ^ s * F₂ (r + 1)) := by
        intro i hi
        rw [map_add, map_add]
        congr 1
        have ha : PowerSeries.C (t r) * PowerSeries.X ^ s * F₁ (r + 1) =
            PowerSeries.C (t r) * (PowerSeries.X ^ s * F₁ (r + 1)) := by ring
        have hb : PowerSeries.C (t r) * PowerSeries.X ^ s * F₂ (r + 1) =
            PowerSeries.C (t r) * (PowerSeries.X ^ s * F₂ (r + 1)) := by ring
        rw [ha, hb]
        refine coeff_mul_eq_of_coeff_eq (fun _ _ => rfl) (fun j hj => ?_) i hi
        rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
        split_ifs with hjs
        · exact ih (j - s) (by omega) (r + 1)
        · rfl
      refine coeff_eq_of_mul_eq hconst1 hdenom ?_ k (le_refl k)
      intro i _
      rw [mul_comm (1 + _), h1 r, mul_comm (1 + _), h2 r]
  intro r
  ext k
  exact hcoeff k r

private noncomputable def expand2 {K : Type} [CommRing K] (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun k => if k % 2 = 0 then PowerSeries.coeff (k / 2) f else 0

private lemma coeff_expand2 {K : Type} [CommRing K] (f : PowerSeries K) (k : ℕ) :
    PowerSeries.coeff k (expand2 f) = if k % 2 = 0 then PowerSeries.coeff (k / 2) f else 0 := by
  unfold expand2
  exact PowerSeries.coeff_mk k _

private lemma expand2_add {K : Type} [CommRing K] (f g : PowerSeries K) :
    expand2 (f + g) = expand2 f + expand2 g := by
  ext k
  rw [map_add, coeff_expand2, coeff_expand2, coeff_expand2, map_add]
  split_ifs <;> simp

private lemma expand2_one {K : Type} [CommRing K] :
    expand2 (1 : PowerSeries K) = 1 := by
  ext k
  rw [coeff_expand2, PowerSeries.coeff_one, PowerSeries.coeff_one]
  cases k with
  | zero => simp
  | succ m =>
    by_cases h1 : (m + 1) % 2 = 0
    · have h2 : (m + 1) / 2 ≠ 0 := by omega
      simp [h1, h2]
    · simp [h1]

private lemma expand2_C {K : Type} [CommRing K] (a : K) :
    expand2 (PowerSeries.C a) = PowerSeries.C a := by
  ext k
  rw [coeff_expand2, PowerSeries.coeff_C, PowerSeries.coeff_C]
  cases k with
  | zero => simp
  | succ m =>
    by_cases h1 : (m + 1) % 2 = 0
    · have h2 : (m + 1) / 2 ≠ 0 := by omega
      simp [h1, h2]
    · simp [h1]

private lemma expand2_X_pow {K : Type} [CommRing K] (m : ℕ) :
    expand2 (PowerSeries.X ^ m : PowerSeries K) = PowerSeries.X ^ (2 * m) := by
  ext k
  rw [coeff_expand2, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  split_ifs <;> first | rfl | omega

private lemma expand2_mul {K : Type} [CommRing K] (f g : PowerSeries K) :
    expand2 (f * g) = expand2 f * expand2 g := by
  ext k
  rw [coeff_expand2, PowerSeries.coeff_mul k (expand2 f) (expand2 g)]
  split_ifs with hk
  · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    subst hm
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv, PowerSeries.coeff_mul]
    symm
    have hfilt : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m),
        PowerSeries.coeff p.1 (expand2 f) * PowerSeries.coeff p.2 (expand2 g) =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (2 * m)).filter (fun p => p.1 % 2 = 0),
        PowerSeries.coeff p.1 (expand2 f) * PowerSeries.coeff p.2 (expand2 g) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      have hodd : p.1 % 2 ≠ 0 := by
        intro h0
        exact hnot (Finset.mem_filter.mpr ⟨hp, h0⟩)
      rw [coeff_expand2]
      simp [hodd]
    rw [hfilt]
    refine Finset.sum_nbij'
      (fun p => (p.1 / 2, p.2 / 2))
      (fun q => (2 * q.1, 2 * q.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
    · intro q hq
      have hq1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), by omega⟩
    · intro p hp
      have hp1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2
      ext <;> dsimp <;> omega
    · intro q _
      ext <;> dsimp <;> omega
    · intro p hp
      have hp1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2
      have hp3 : p.2 % 2 = 0 := by omega
      rw [coeff_expand2, coeff_expand2]
      simp [hp2, hp3]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_expand2, coeff_expand2]
    by_cases h1 : p.1 % 2 = 0
    · have h2 : p.2 % 2 ≠ 0 := by omega
      simp [h1, h2]
    · simp [h1]

open Classical in
private lemma foldingSign_even {K : Type} [CommRing K] (r : ℕ) :
    (if ∃ k m : ℕ, 2 * r + 1 = 2 ^ k * (4 * m + 1) then (1 : K) else -1) = (-1 : K) ^ r := by
  have hiff : (∃ k m : ℕ, 2 * r + 1 = 2 ^ k * (4 * m + 1)) ↔ r % 2 = 0 := by
    constructor
    · rintro ⟨k, m, h⟩
      cases k with
      | zero =>
        simp at h
        omega
      | succ k' =>
        have h2 : 2 ∣ 2 ^ (k' + 1) * (4 * m + 1) := by
          rw [pow_succ', mul_assoc]
          exact dvd_mul_right 2 _
        rw [← h] at h2
        omega
    · intro hr
      refine ⟨0, r / 2, ?_⟩
      simp
      omega
  by_cases hr : r % 2 = 0
  · have hpos : ∃ k m : ℕ, 2 * r + 1 = 2 ^ k * (4 * m + 1) := hiff.mpr hr
    simp only [hpos, ↓reduceIte]
    obtain ⟨q, hq⟩ : ∃ q, r = 2 * q := ⟨r / 2, by omega⟩
    rw [hq, pow_mul]
    simp
  · have hneg : ¬ ∃ k m : ℕ, 2 * r + 1 = 2 ^ k * (4 * m + 1) := fun h => hr (hiff.mp h)
    simp only [hneg, ↓reduceIte]
    obtain ⟨q, hq⟩ : ∃ q, r = 2 * q + 1 := ⟨r / 2, by omega⟩
    rw [hq, pow_succ, pow_mul]
    simp

open Classical in
private lemma foldingSign_odd {K : Type} [CommRing K] (r : ℕ) :
    (if ∃ k m : ℕ, (2 * r + 1) + 1 = 2 ^ k * (4 * m + 1) then (1 : K) else -1) =
    (if ∃ k m : ℕ, r + 1 = 2 ^ k * (4 * m + 1) then (1 : K) else -1) := by
  have hiff : (∃ k m : ℕ, (2 * r + 1) + 1 = 2 ^ k * (4 * m + 1)) ↔
      (∃ k m : ℕ, r + 1 = 2 ^ k * (4 * m + 1)) := by
    constructor
    · rintro ⟨k, m, h⟩
      cases k with
      | zero =>
        simp at h
        omega
      | succ k' =>
        refine ⟨k', m, ?_⟩
        rw [pow_succ', mul_assoc] at h
        omega
    · rintro ⟨k, m, h⟩
      refine ⟨k + 1, m, ?_⟩
      rw [pow_succ', mul_assoc]
      omega
  by_cases hr : ∃ k m : ℕ, r + 1 = 2 ^ k * (4 * m + 1)
  · have hr' : ∃ k m : ℕ, (2 * r + 1) + 1 = 2 ^ k * (4 * m + 1) := hiff.mpr hr
    simp only [hr, hr', ↓reduceIte]
  · have hr' : ¬ ∃ k m : ℕ, (2 * r + 1) + 1 = 2 ^ k * (4 * m + 1) := fun h => hr (hiff.mp h)
    simp only [hr, hr', ↓reduceIte]

open Classical in
private lemma foldingSign_zero {K : Type} [CommRing K] :
    (if ∃ k m : ℕ, 0 + 1 = 2 ^ k * (4 * m + 1) then (1 : K) else -1) = 1 := by
  have h0 : ∃ k m : ℕ, 0 + 1 = 2 ^ k * (4 * m + 1) := ⟨0, 0, by norm_num⟩
  simp only [h0, ↓reduceIte]

private lemma self_sim_unique {K : Type} [CommRing K] (f g : PowerSeries K)
    (hf : f = -PowerSeries.X ^ 4 + PowerSeries.X ^ 4 * expand2 f)
    (hg : g = -PowerSeries.X ^ 4 + PowerSeries.X ^ 4 * expand2 g) :
    f = g := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [hf, hg, map_add, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    congr 1
    split_ifs with hk
    · rw [coeff_expand2, coeff_expand2]
      split_ifs with hev
      · exact ih ((k - 4) / 2) (by omega)
      · rfl
    · rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro K _ b c hb hc
  classical
  let rueppel : PowerSeries K := PowerSeries.mk fun j =>
    if j = 0 then 1
    else if j = 1 then c
    else if ∃ k : ℕ, j = 2 ^ (k + 2) - 1 then b
    else 0
  let foldingSign : ℕ → K := fun n =>
    if ∃ k m : ℕ, n + 1 = 2 ^ k * (4 * m + 1) then 1 else -1
  let parameter : ℕ → K := fun j =>
    let n := j / 8
    let alternating := (-1 : K) ^ n * (b / c ^ 2)
    let folding := foldingSign n / b
    match j % 8 with
    | 0 => c
    | 1 => -c
    | 2 => -alternating
    | 3 => alternating
    | 4 => -c
    | 5 => c
    | 6 => -folding
    | _ => folding
  let convergent : ℕ → PowerSeries K := fun depth =>
    (List.range depth).foldr
      (fun j tail => PowerSeries.invOfUnit
        (1 - PowerSeries.C (parameter j) * PowerSeries.X * tail) 1)
      1
  change ∀ n : ℕ, PowerSeries.coeff n (convergent n) = PowerSeries.coeff n rueppel
  let G : ℕ → PowerSeries K := cfInf parameter
  have hGmul : ∀ j, G j * (1 - PowerSeries.C (parameter j) * PowerSeries.X * G (j + 1)) = 1 :=
    cfInf_mul parameter
  have hparam_pair : ∀ m, parameter (2 * m + 1) = -parameter (2 * m) := by
    intro m
    have hdiv : (2 * m + 1) / 8 = (2 * m) / 8 := by omega
    have hmod : (2 * m) % 8 = 0 ∨ (2 * m) % 8 = 2 ∨ (2 * m) % 8 = 4 ∨ (2 * m) % 8 = 6 := by omega
    rcases hmod with h | h | h | h
    · have h1 : (2 * m + 1) % 8 = 1 := by omega
      simp [parameter, h, h1]
    · have h1 : (2 * m + 1) % 8 = 3 := by omega
      simp [parameter, hdiv, h, h1]
    · have h1 : (2 * m + 1) % 8 = 5 := by omega
      simp [parameter, h, h1]
    · have h1 : (2 * m + 1) % 8 = 7 := by omega
      simp [parameter, hdiv, h, h1]
  let u : ℕ → K := fun m => parameter (2 * m)
  let H : ℕ → PowerSeries K := fun m => G (2 * m) - 1
  have hH : ∀ m, H m * (1 + PowerSeries.C (u m) * PowerSeries.X ^ 1 * H (m + 1)) =
      PowerSeries.C (u m) * PowerSeries.X ^ 1 :=
    initial_contraction parameter G hGmul hparam_pair
  have hu0 : u 0 = c := by simp [u, parameter]
  have hu4n0 : ∀ n, u (4 * n) = c := by
    intro n
    have h1 : 2 * (4 * n) % 8 = 0 := by omega
    simp [u, parameter, h1]
  have hu4n1 : ∀ n, u (4 * n + 1) = -((-1 : K) ^ n * (b / c ^ 2)) := by
    intro n
    have h1 : 2 * (4 * n + 1) / 8 = n := by omega
    have h2 : 2 * (4 * n + 1) % 8 = 2 := by omega
    simp [u, parameter, h1, h2]
  have hu4n2 : ∀ n, u (4 * n + 2) = -c := by
    intro n
    have h1 : 2 * (4 * n + 2) % 8 = 4 := by omega
    simp [u, parameter, h1]
  have hu4n3 : ∀ n, u (4 * n + 3) = -(foldingSign n / b) := by
    intro n
    have h1 : 2 * (4 * n + 3) / 8 = n := by omega
    have h2 : 2 * (4 * n + 3) % 8 = 6 := by omega
    simp [u, parameter, h1, h2]
  have hu_pair : ∀ r, u (2 * r + 1) * u (2 * r + 2) = -(u (2 * r) * u (2 * r + 1)) := by
    intro r
    rcases Nat.even_or_odd r with ⟨n, hn⟩ | ⟨n, hn⟩
    · subst hn
      have e0 : 2 * (n + n) = 4 * n := by omega
      rw [e0, hu4n0, hu4n1, hu4n2]
      ring
    · subst hn
      have e0 : 2 * (2 * n + 1) = 4 * n + 2 := by omega
      have e1 : 4 * n + 2 + 1 = 4 * n + 3 := by omega
      have e2 : 4 * n + 2 + 2 = 4 * (n + 1) := by omega
      rw [e0, e1, e2, hu4n2, hu4n3, hu4n0]
      ring
  obtain ⟨Z, hHZ, hZ⟩ := unified_contraction 1 (le_refl 1) u H hH hu_pair
  let v : ℕ → K := fun r => u (2 * r) * u (2 * r + 1)
  have hv2n : ∀ n, v (2 * n) = -((-1 : K) ^ n * (b / c)) := by
    intro n
    have e0 : 2 * (2 * n) = 4 * n := by omega
    simp only [v, e0, hu4n0, hu4n1]
    field_simp [hc]
  have hv2n1 : ∀ n, v (2 * n + 1) = c * (foldingSign n / b) := by
    intro n
    have e0 : 2 * (2 * n + 1) = 4 * n + 2 := by omega
    have e1 : 4 * n + 2 + 1 = 4 * n + 3 := by omega
    simp only [v, e0, e1, hu4n2, hu4n3]
    ring
  have hv_pair : ∀ n, v (2 * n + 1) * v (2 * n + 2) = -(v (2 * n) * v (2 * n + 1)) := by
    intro n
    have e2 : 2 * n + 2 = 2 * (n + 1) := by omega
    rw [e2, hv2n n, hv2n1 n, hv2n (n + 1), pow_succ]
    ring
  obtain ⟨D, hZD, hD⟩ := unified_contraction 2 (by omega) v Z hZ hv_pair
  let t : ℕ → K := fun n => v (2 * n) * v (2 * n + 1)
  have ht_formula : ∀ n, t n = -((-1 : K) ^ n * foldingSign n) := by
    intro n
    simp only [t, hv2n n, hv2n1 n]
    field_simp [hb, hc]
  have ht_even : ∀ r, t (2 * r) = -((-1 : K) ^ r) := by
    intro r
    rw [ht_formula (2 * r), pow_mul]
    have hf : foldingSign (2 * r) = (-1 : K) ^ r := foldingSign_even r
    rw [hf]
    simp
  have ht_odd : ∀ r, t (2 * r + 1) = foldingSign r := by
    intro r
    rw [ht_formula (2 * r + 1), pow_succ, pow_mul]
    have hf : foldingSign (2 * r + 1) = foldingSign r := foldingSign_odd r
    rw [hf]
    simp
  have ht_prod : ∀ r, t (2 * r) * t (2 * r + 1) = t r := by
    intro r
    rw [ht_even r, ht_odd r, ht_formula r]
    ring
  have ht_pair : ∀ r, t (2 * r + 1) * t (2 * r + 2) = -(t (2 * r) * t (2 * r + 1)) := by
    intro r
    have e2 : 2 * r + 2 = 2 * (r + 1) := by omega
    rw [e2, ht_even r, ht_odd r, ht_even (r + 1), pow_succ]
    ring
  obtain ⟨D', hDD', hD'⟩ := unified_contraction 4 (by omega) t D hD ht_pair
  have hD'_eq : ∀ r, D' r * (1 + PowerSeries.C (t r) * PowerSeries.X ^ 8 * D' (r + 1)) =
      PowerSeries.C (t r) * PowerSeries.X ^ 8 := by
    intro r
    have hr := hD' r
    rw [ht_prod r] at hr
    exact hr
  have hexpD : ∀ r, expand2 (D r) * (1 + PowerSeries.C (t r) * PowerSeries.X ^ 8 * expand2 (D (r + 1))) =
      PowerSeries.C (t r) * PowerSeries.X ^ 8 := by
    intro r
    have hr := congrArg expand2 (hD r)
    rw [expand2_mul, expand2_add, expand2_one, expand2_mul, expand2_mul,
      expand2_C, expand2_X_pow] at hr
    exact hr
  have hD'_is_exp : ∀ r, D' r = expand2 (D r) :=
    recur_unique 8 (by omega) t D' (fun r => expand2 (D r)) hD'_eq hexpD
  have ht0 : t 0 = -1 := by
    rw [ht_formula 0]
    have hf0 : foldingSign 0 = 1 := foldingSign_zero
    rw [hf0]
    simp
  have hD0_eq : D 0 = -PowerSeries.X ^ 4 + PowerSeries.X ^ 4 * expand2 (D 0) := by
    have h1 := hDD'
    rw [hD'_is_exp 0, ht0, map_neg, map_one] at h1
    linear_combination h1
  let targetD : PowerSeries K := PowerSeries.mk fun j =>
    if ∃ k : ℕ, j + 4 = 2 ^ (k + 3) then -1 else 0
  have htargetD_eq : targetD = -PowerSeries.X ^ 4 + PowerSeries.X ^ 4 * expand2 targetD := by
    ext j
    rw [map_add, map_neg, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul']
    have hmk : PowerSeries.coeff j targetD =
        if ∃ k : ℕ, j + 4 = 2 ^ (k + 3) then (-1 : K) else 0 := PowerSeries.coeff_mk j _
    rw [hmk]
    by_cases hj4 : j < 4
    · have hno : ¬ ∃ k : ℕ, j + 4 = 2 ^ (k + 3) := by
        rintro ⟨k, hk⟩
        have h8 : 8 ≤ 2 ^ (k + 3) := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hne : j ≠ 4 := by omega
      have hnge : ¬ 4 ≤ j := by omega
      simp [hno, hne, hnge]
    · by_cases heq4 : j = 4
      · subst heq4
        have hyes : ∃ k : ℕ, 4 + 4 = 2 ^ (k + 3) := ⟨0, by norm_num⟩
        have hc0 : PowerSeries.coeff 0 targetD = 0 := by
          rw [PowerSeries.coeff_mk]
          have hno : ¬ ∃ k : ℕ, 0 + 4 = 2 ^ (k + 3) := by
            rintro ⟨k, hk⟩
            have h8 : 8 ≤ 2 ^ (k + 3) := by
              calc 8 = 2 ^ 3 := by norm_num
                _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          simp [hno]
        simp [hyes, coeff_expand2, hc0]
      · have hge4 : 4 ≤ j := by omega
        simp only [heq4, hge4, ↓reduceIte, neg_zero, zero_add, coeff_expand2]
        by_cases hev : (j - 4) % 2 = 0
        · simp only [hev, ↓reduceIte, targetD, PowerSeries.coeff_mk]
          have hiff : (∃ k : ℕ, j + 4 = 2 ^ (k + 3)) ↔ (∃ k : ℕ, (j - 4) / 2 + 4 = 2 ^ (k + 3)) := by
            constructor
            · rintro ⟨k, hk⟩
              cases k with
              | zero =>
                norm_num at hk
                omega
              | succ k' =>
                refine ⟨k', ?_⟩
                have hp : 2 ^ (k' + 1 + 3) = 2 * 2 ^ (k' + 3) := by
                  rw [show k' + 1 + 3 = (k' + 3) + 1 by omega, pow_succ']
                omega
            · rintro ⟨k, hk⟩
              refine ⟨k + 1, ?_⟩
              have hp : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
                rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']
              omega
          by_cases h : ∃ k : ℕ, (j - 4) / 2 + 4 = 2 ^ (k + 3)
          · have h' : ∃ k : ℕ, j + 4 = 2 ^ (k + 3) := hiff.mpr h
            simp only [h, h', ↓reduceIte]
          · have h' : ¬ ∃ k : ℕ, j + 4 = 2 ^ (k + 3) := fun hx => h (hiff.mp hx)
            simp only [h, h', ↓reduceIte]
        · simp only [hev, ↓reduceIte]
          have hno : ¬ ∃ k : ℕ, j + 4 = 2 ^ (k + 3) := by
            rintro ⟨k, hk⟩
            have h2 : 2 ∣ 2 ^ (k + 3) := by
              rw [show k + 3 = (k + 2) + 1 by omega, pow_succ']
              exact dvd_mul_right 2 _
            rw [← hk] at h2
            omega
          simp only [hno, ↓reduceIte]
  have hD0_target : D 0 = targetD := self_sim_unique (D 0) targetD hD0_eq htargetD_eq
  have hv0 : v 0 = -(b / c) := by
    have := hv2n 0
    simpa using this
  have hG0_formula : G 0 = 1 + PowerSeries.C c * PowerSeries.X +
      PowerSeries.C b * PowerSeries.X ^ 3 - PowerSeries.C b * PowerSeries.X ^ 3 * targetD := by
    have hG0H : G 0 = 1 + H 0 := by simp [H]
    rw [hG0H, hHZ, hZD, hD0_target, hu0, hv0]
    have hcb : PowerSeries.C c * PowerSeries.C (-(b / c)) = -PowerSeries.C b := by
      rw [← map_mul, ← map_neg]
      congr 1
      field_simp [hc]
    have hpow : (PowerSeries.X : PowerSeries K) ^ 1 * PowerSeries.X ^ 2 = PowerSeries.X ^ 3 := by
      rw [← pow_add]
    calc 1 + PowerSeries.C c * PowerSeries.X ^ 1 *
            (1 - PowerSeries.C (-(b / c)) * PowerSeries.X ^ 2 * (1 - targetD))
        = 1 + PowerSeries.C c * PowerSeries.X -
            (PowerSeries.C c * PowerSeries.C (-(b / c))) *
              (PowerSeries.X ^ 1 * PowerSeries.X ^ 2) * (1 - targetD) := by ring
      _ = 1 + PowerSeries.C c * PowerSeries.X - (-PowerSeries.C b) * PowerSeries.X ^ 3 * (1 - targetD) := by
          rw [hcb, hpow]
      _ = 1 + PowerSeries.C c * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 3 -
            PowerSeries.C b * PowerSeries.X ^ 3 * targetD := by ring
  have hG0_rueppel : G 0 = rueppel := by
    rw [hG0_formula]
    ext j
    rw [PowerSeries.coeff_mk]
    have hCX : PowerSeries.coeff j (PowerSeries.C c * PowerSeries.X) = if j = 1 then c else 0 := by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      split_ifs <;> simp
    have hCX3 : PowerSeries.coeff j (PowerSeries.C b * PowerSeries.X ^ 3) = if j = 3 then b else 0 := by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    have hCX3T : PowerSeries.coeff j (PowerSeries.C b * PowerSeries.X ^ 3 * targetD) =
        b * (if 3 ≤ j then PowerSeries.coeff (j - 3) targetD else 0) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    rw [map_sub, map_add, map_add, PowerSeries.coeff_one, hCX, hCX3, hCX3T]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · by_cases hj1 : j = 1
      · subst hj1; simp
      · by_cases hj2 : j = 2
        · subst hj2
          have hno : ¬ ∃ k : ℕ, 2 = 2 ^ (k + 2) - 1 := by
            rintro ⟨k, hk⟩
            have h4 : 4 ≤ 2 ^ (k + 2) := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          simp [hno]
        · by_cases hj3 : j = 3
          · subst hj3
            have hyes : ∃ k : ℕ, 3 = 2 ^ (k + 2) - 1 := ⟨0, by norm_num⟩
            have hc0 : PowerSeries.coeff 0 targetD = 0 := by
              rw [PowerSeries.coeff_mk]
              have hno : ¬ ∃ k : ℕ, 0 + 4 = 2 ^ (k + 3) := by
                rintro ⟨k, hk⟩
                have h8 : 8 ≤ 2 ^ (k + 3) := by
                  calc 8 = 2 ^ 3 := by norm_num
                    _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
                omega
              simp [hno]
            simp [hyes, hc0]
          · have hge3 : 3 ≤ j := by omega
            simp only [hj0, hj1, hj3, hge3, ↓reduceIte, targetD, PowerSeries.coeff_mk]
            have hiff : (∃ k : ℕ, j - 3 + 4 = 2 ^ (k + 3)) ↔ (∃ k : ℕ, j = 2 ^ (k + 2) - 1) := by
              constructor
              · rintro ⟨k, hk⟩
                refine ⟨k + 1, ?_⟩
                have h8 : 8 ≤ 2 ^ (k + 3) := by
                  calc 8 = 2 ^ 3 := by norm_num
                    _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
                have heq : k + 1 + 2 = k + 3 := by omega
                rw [heq]
                omega
              · rintro ⟨k, hk⟩
                cases k with
                | zero =>
                  norm_num at hk
                  omega
                | succ k' =>
                  refine ⟨k', ?_⟩
                  have h8 : 8 ≤ 2 ^ (k' + 3) := by
                    calc 8 = 2 ^ 3 := by norm_num
                      _ ≤ 2 ^ (k' + 3) := Nat.pow_le_pow_right (by omega) (by omega)
                  have heq : k' + 1 + 2 = k' + 3 := by omega
                  rw [heq] at hk
                  omega
            by_cases h : ∃ k : ℕ, j = 2 ^ (k + 2) - 1
            · have h' : ∃ k : ℕ, j - 3 + 4 = 2 ^ (k + 3) := hiff.mpr h
              simp only [h, h', ↓reduceIte]
              ring
            · have h' : ¬ ∃ k : ℕ, j - 3 + 4 = 2 ^ (k + 3) := fun hx => h (hiff.mp hx)
              simp only [h, h', ↓reduceIte]
              ring
  intro n
  have hconv : convergent n = cfFin parameter 0 n := (cfFin_zero_eq_foldr parameter n).symm
  rw [hconv, ← coeff_cfInf_eq_cfFin parameter 0 n n (le_refl n)]
  change PowerSeries.coeff n (G 0) = PowerSeries.coeff n rueppel
  rw [hG0_rueppel]
