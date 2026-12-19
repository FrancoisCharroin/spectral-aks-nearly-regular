import SpectralAKS.Defs

/-!
# Step 2 (Part A): Negative-Diagonal Shifted Theorem B-W2 (Lemma 2.1)

Formalizes the diagonally shifted matrix `W_sh = A - λ_+ I_m` and proves ALL THREE parts of
**Lemma 2.1** from `PROOFS_SPECTRAL_AKS.md` with exact shift cancellation `-κ / (1 - η)`:
1. `lemma2_1_master_family`: Master Family for all `u ∈ (max(η, γ_cap), 1)`.
2. `lemma2_1_exact_sharp`: Exact Sharp Bound (covering both `ε̃₀ = 0` and `ε̃₀ > 0`).
3. `lemma2_1_unconditional_closed_form` & `lemma2_1_closed_form_anti`: Unconditional Closed Form
   for all `η ∈ [0, 1/3]` (including `η = 0` and `η < γ_cap`) and strict monotonicity in `η`.
-/

open Finset BigOperators

namespace SpectralAKS

section ShiftedMatrix

variable {m : ℕ}

/-- Diagonally shifted matrix `W_sh = A - λ_+ I_m`. -/
def shiftedMat (A : Fin m → Fin m → ℝ) (lam_plus : ℝ) (i j : Fin m) : ℝ :=
  A i j - if i = j then lam_plus else 0

lemma shiftedMat_symm (A : Fin m → Fin m → ℝ) (lam_plus : ℝ) (hA : IsSymmMat A) :
    IsSymmMat (shiftedMat A lam_plus) := by
  intro i j
  unfold shiftedMat
  rw [hA i j]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Exact quadratic-form identity `wᵀ W_sh w = wᵀ A w - λ_+ ∑ w_i²`. -/
lemma quadForm_shiftedMat (A : Fin m → Fin m → ℝ) (lam_plus : ℝ) (w : Fin m → ℝ) :
    quadForm (shiftedMat A lam_plus) w =
      quadForm A w - lam_plus * ∑ i : Fin m, (w i) ^ 2 := by
  unfold quadForm shiftedMat
  have hrow : ∀ i : Fin m,
      (∑ j : Fin m, w i * (A i j - if i = j then lam_plus else 0) * w j) =
      (∑ j : Fin m, w i * A i j * w j) - lam_plus * (w i) ^ 2 := by
    intro i
    have hsplit : ∀ j : Fin m,
        w i * (A i j - if i = j then lam_plus else 0) * w j =
        w i * A i j * w j - (if i = j then lam_plus * (w i) ^ 2 else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    simp
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Exact matrix-vector identity `(W_sh w)_i = (A w)_i - λ_+ w_i`. -/
lemma matVec_shiftedMat (A : Fin m → Fin m → ℝ) (lam_plus : ℝ) (w : Fin m → ℝ) (i : Fin m) :
    matVec (shiftedMat A lam_plus) w i = matVec A w i - lam_plus * w i := by
  unfold matVec shiftedMat
  have hsplit : ∀ j : Fin m,
      (A i j - if i = j then lam_plus else 0) * w j =
      A i j * w j - (if i = j then lam_plus * w i else 0) := by
    intro j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  simp

/-- Exact `1⊥`-concavity: if `OneSidedSpectralBound A lam_plus`, then `uᵀ W_sh u ≤ 0` on `1_m^⊥`. -/
lemma quadForm_shiftedMat_nonpos_on_orth (A : Fin m → Fin m → ℝ) (lam_plus : ℝ)
    (hspec : OneSidedSpectralBound A lam_plus) (u : Fin m → ℝ) (hu : ∑ i : Fin m, u i = 0) :
    quadForm (shiftedMat A lam_plus) u ≤ 0 := by
  rw [quadForm_shiftedMat]
  linarith [hspec u hu]

/-- Monotonicity of fractional density cap: a cap at exact mass `γ_cap * m` extends to all
    masses `u * m ≥ γ_cap * m` via scaling `w ↦ (γ_cap * m / ∑ w) * w`. -/
lemma hasFractionalCap_of_exact (A : Fin m → Fin m → ℝ) (γ_cap cap : ℝ)
    (hγ : 0 < γ_cap) (hm : 0 < m)
    (hexact : ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      (∑ i : Fin m, w i) = γ_cap * (m : ℝ) → quadForm A w ≤ cap * (γ_cap * (m : ℝ)) ^ 2) :
    HasFractionalCap A γ_cap cap := by
  intro w hw hsum
  set W := ∑ i : Fin m, w i
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hWpos : 0 < W := lt_of_lt_of_le (mul_pos hγ hmpos) hsum
  set s := γ_cap * (m : ℝ) / W
  have hs_pos : 0 < s := div_pos (mul_pos hγ hmpos) hWpos
  have hs_le : s ≤ 1 := (div_le_one hWpos).mpr hsum
  let w' : Fin m → ℝ := fun i => s * w i
  have hw'_box : ∀ i, 0 ≤ w' i ∧ w' i ≤ 1 := by
    intro i
    refine ⟨mul_nonneg hs_pos.le (hw i).1, ?_⟩
    calc s * w i ≤ 1 * 1 := mul_le_mul hs_le (hw i).2 (hw i).1 zero_le_one
      _ = 1 := one_mul 1
  have hw'_sum : ∑ i : Fin m, w' i = γ_cap * (m : ℝ) := by
    dsimp [w']
    rw [← Finset.mul_sum]
    change s * W = γ_cap * (m : ℝ)
    dsimp [s]
    exact div_mul_cancel₀ _ hWpos.ne'
  have hw'_quad : quadForm A w' = s ^ 2 * quadForm A w := by
    unfold quadForm
    dsimp [w']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have hbound := hexact w' hw'_box hw'_sum
  rw [hw'_quad] at hbound
  have hsW : γ_cap * (m : ℝ) = s * W := (div_mul_cancel₀ _ hWpos.ne').symm
  rw [hsW, mul_pow] at hbound
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  nlinarith

/-- Shifted internal density `d_sh(S) = (1 / |S|^2) * 1_Sᵀ W_sh 1_S`. -/
noncomputable def shiftedDensity (A : Fin m → Fin m → ℝ) (lam_plus : ℝ)
    (S : Finset (Fin m)) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, shiftedMat A lam_plus i j) / ((S.card : ℝ) ^ 2)

/-- Helper: `1_Sᵀ W_sh 1_S = (∑_{i,j ∈ S} A_{ij}) - λ_+ |S|`. -/
lemma sum_shiftedMat_eq (A : Fin m → Fin m → ℝ) (lam_plus : ℝ) (S : Finset (Fin m)) :
    (∑ i ∈ S, ∑ j ∈ S, shiftedMat A lam_plus i j) =
      (∑ i ∈ S, ∑ j ∈ S, A i j) - lam_plus * (S.card : ℝ) := by
  unfold shiftedMat
  have hrow : ∀ i ∈ S, (∑ j ∈ S, (A i j - if i = j then lam_plus else 0)) =
      (∑ j ∈ S, A i j) - lam_plus := by
    intro i hi
    rw [Finset.sum_sub_distrib]
    simp [hi]
  rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

end ShiftedMatrix

section Lemma2_1

/-- **Lemma 2.1(1) (Negative-Diagonal Shifted Theorem B-W2 — Master Family).**
With exact shift cancellation `-κ / (1 - η)`, for any `S ⊆ Fin m` of fractional size
`|S|/m = 1 - η` (`η ∈ (0, 1)`) and every `u ∈ (max(η, γ_cap), 1)`:
`d_sh(S) / ρ' ≥ ((u - η)/(1 - η) - (1 + ε̃₀) u^2) / ((u - η)(1 - u)) - κ / (1 - η)`. -/
theorem lemma2_1_master_family {m : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (hAnonneg : ∀ i j, 0 ≤ A i j)
    (lam_plus γ_cap ε_tilde : ℝ) (_hlam : 0 ≤ lam_plus)
    (ρ' : ℝ) (hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, A i j) / ((m : ℝ) ^ 2))
    (hρ'_pos : 0 < ρ')
    (hcap : HasFractionalCap A γ_cap ((1 + ε_tilde) * ρ'))
    (S : Finset (Fin m)) (hS_pos : 0 < S.card) (hS_lt : S.card < m)
    (u : ℝ) (hu_eta : 1 - (S.card : ℝ) / (m : ℝ) < u)
    (hu_cap : γ_cap ≤ u) (hu_lt1 : u < 1) :
    let η : ℝ := 1 - (S.card : ℝ) / (m : ℝ)
    let κ : ℝ := lam_plus / ((m : ℝ) * ρ')
    shiftedDensity A lam_plus S / ρ' ≥
      ((u - η) / (1 - η) - (1 + ε_tilde) * u ^ 2) / ((u - η) * (1 - u)) - κ / (1 - η) := by
  classical
  intro η κ
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by positivity
  have h1eta_eq : 1 - η = (S.card : ℝ) / (m : ℝ) := by dsimp [η]; ring
  have h1eta_pos : 0 < 1 - η := by rw [h1eta_eq]; exact div_pos hSpos hmpos
  let B : Finset (Fin m) := Finset.univ \ S
  have hB_card : (B.card : ℝ) = (m : ℝ) - (S.card : ℝ) := by
    have hle : S.card ≤ m := hS_lt.le
    have hcard : B.card = m - S.card := by
      dsimp [B]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    rw [hcard, Nat.cast_sub hle]
  have heta_eq : η = (B.card : ℝ) / (m : ℝ) := by
    rw [hB_card]; dsimp [η]; field_simp
  have hB_pos : 0 < (B.card : ℝ) := by
    rw [hB_card]
    have : (S.card : ℝ) < (m : ℝ) := by exact_mod_cast hS_lt
    linarith
  have heta_pos : 0 < η := by rw [heta_eq]; exact div_pos hB_pos hmpos
  -- Define shifted quadratic blocks X_sh, Y_sh, Z_sh
  set W := shiftedMat A lam_plus
  set X_sh : ℝ := (∑ i ∈ S, ∑ j ∈ S, W i j) / ((m : ℝ) ^ 2)
  set Y_sh : ℝ := (∑ i ∈ B, ∑ j ∈ B, W i j) / ((m : ℝ) ^ 2)
  set Z_sh : ℝ := (2 * ∑ i ∈ S, ∑ j ∈ B, W i j) / ((m : ℝ) ^ 2)
  set ρ_sh : ℝ := (∑ i : Fin m, ∑ j : Fin m, W i j) / ((m : ℝ) ^ 2)
  have hX_eq : X_sh = (1 - η) ^ 2 * shiftedDensity A lam_plus S := by
    dsimp [X_sh, shiftedDensity, W]
    rw [h1eta_eq]
    field_simp
  have hρ_sh_eq : ρ_sh = (1 - κ) * ρ' := by
    dsimp [ρ_sh, W, κ]
    rw [sum_shiftedMat_eq A lam_plus Finset.univ, Finset.card_univ, Fintype.card_fin]
    have hsumA : (∑ i : Fin m, ∑ j : Fin m, A i j) = ρ' * (m : ℝ) ^ 2 := by
      rw [hρ'_def]; field_simp
    rw [hsumA]
    field_simp
  have hY_ge : Y_sh ≥ -κ * η * ρ' := by
    dsimp [Y_sh, W, κ]
    rw [sum_shiftedMat_eq A lam_plus B, heta_eq]
    have hA_B : 0 ≤ ∑ i ∈ B, ∑ j ∈ B, A i j :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hAnonneg i j))
    have hbound : ((∑ i ∈ B, ∑ j ∈ B, A i j) - lam_plus * (B.card : ℝ)) / ((m : ℝ) ^ 2) ≥
        (-lam_plus * (B.card : ℝ)) / ((m : ℝ) ^ 2) := by
      have : -lam_plus * (B.card : ℝ) ≤ (∑ i ∈ B, ∑ j ∈ B, A i j) - lam_plus * (B.card : ℝ) := by
        linarith
      exact div_le_div_of_nonneg_right this (sq_nonneg _)
    have hrhs : (-lam_plus * (B.card : ℝ)) / ((m : ℝ) ^ 2) =
        -(lam_plus / ((m : ℝ) * ρ')) * ((B.card : ℝ) / (m : ℝ)) * ρ' := by
      field_simp
    linarith
  have hdisj : Disjoint S B := Finset.disjoint_sdiff
  have hunion : S ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  -- Block decomposition helper for any f
  have hsplit_sum : ∀ f : Fin m → ℝ, (∑ i : Fin m, f i) = (∑ i ∈ S, f i) + (∑ i ∈ B, f i) := by
    intro f
    rw [← hunion, Finset.sum_union hdisj]
  have hsymm_SB : ∑ i ∈ B, ∑ j ∈ S, W i j = ∑ i ∈ S, ∑ j ∈ B, W i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => shiftedMat_symm A lam_plus hAsymm j i))
  have htotal : X_sh + Y_sh + Z_sh = ρ_sh := by
    dsimp [X_sh, Y_sh, Z_sh, ρ_sh]
    have hnum : (∑ i : Fin m, ∑ j : Fin m, W i j) =
        (∑ i ∈ S, ∑ j ∈ S, W i j) + (∑ i ∈ B, ∑ j ∈ B, W i j) +
        2 * (∑ i ∈ S, ∑ j ∈ B, W i j) := by
      rw [hsplit_sum]
      simp_rw [hsplit_sum]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsymm_SB]
      ring
    rw [hnum]; ring
  -- Feasible test vector w(c) = 1_B + c * 1_S ∈ F_m(u)
  set c : ℝ := (u - η) / (1 - η)
  have hc_pos : 0 < c := div_pos (by linarith) h1eta_pos
  have h1c_eq : 1 - c = (1 - u) / (1 - η) := by dsimp [c]; field_simp; ring
  have h1c_pos : 0 < 1 - c := by rw [h1c_eq]; exact div_pos (by linarith) h1eta_pos
  have hc_le1 : c ≤ 1 := by linarith
  let w : Fin m → ℝ := fun i => if i ∈ S then c else 1
  have hw_box : ∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1 := by
    intro i; dsimp [w]; split_ifs
    · exact ⟨hc_pos.le, hc_le1⟩
    · exact ⟨zero_le_one, le_refl 1⟩
  have hw_sum : ∑ i : Fin m, w i = u * (m : ℝ) := by
    rw [hsplit_sum]
    have h1 : ∑ i ∈ S, w i = c * (S.card : ℝ) := by
      have : ∀ i ∈ S, w i = c := fun i hi => if_pos hi
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ i ∈ B, w i = (B.card : ℝ) := by
      have : ∀ i ∈ B, w i = 1 := fun i hi => if_neg (Finset.disjoint_right.mp hdisj hi)
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcS : c * (S.card : ℝ) = (u - η) * (m : ℝ) := by
      dsimp [c]; rw [h1eta_eq]; field_simp [hmpos.ne', hSpos.ne']
    rw [h1, h2, hcS, hB_card]
    have hηm : η * (m : ℝ) = (m : ℝ) - (S.card : ℝ) := by
      dsimp [η]; field_simp [hmpos.ne']
    linarith
  have hw_sq_sum : ∑ i : Fin m, (w i) ^ 2 = (m : ℝ) * (η + c ^ 2 * (1 - η)) := by
    rw [hsplit_sum]
    have h1 : ∑ i ∈ S, (w i) ^ 2 = c ^ 2 * (S.card : ℝ) := by
      have : ∀ i ∈ S, (w i) ^ 2 = c ^ 2 := fun i hi => by simp [w, hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ i ∈ B, (w i) ^ 2 = (B.card : ℝ) := by
      have : ∀ i ∈ B, (w i) ^ 2 = 1 := fun i hi => by
        simp [w, Finset.disjoint_right.mp hdisj hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, h2, h1eta_eq, heta_eq]
    field_simp
    ring
  -- Exact expansion of (1/m^2) wᵀ W_sh w
  have hw_quad_W : quadForm W w / ((m : ℝ) ^ 2) =
      c * ρ_sh + (1 - c) * Y_sh - c * (1 - c) * X_sh := by
    have hq : quadForm W w =
        c ^ 2 * (∑ i ∈ S, ∑ j ∈ S, W i j) + (∑ i ∈ B, ∑ j ∈ B, W i j) +
        c * (2 * ∑ i ∈ S, ∑ j ∈ B, W i j) := by
      unfold quadForm
      rw [hsplit_sum]
      simp_rw [hsplit_sum]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hSS : (∑ i ∈ S, ∑ j ∈ S, w i * W i j * w j) = c ^ 2 * ∑ i ∈ S, ∑ j ∈ S, W i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => by simp [w, hi, hj]; ring)
      have hBB : (∑ i ∈ B, ∑ j ∈ B, w i * W i j * w j) = ∑ i ∈ B, ∑ j ∈ B, W i j := by
        refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
        simp [w, Finset.disjoint_right.mp hdisj hi, Finset.disjoint_right.mp hdisj hj]
      have hSB : (∑ i ∈ S, ∑ j ∈ B, w i * W i j * w j) = c * ∑ i ∈ S, ∑ j ∈ B, W i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => by simp [w, hi, Finset.disjoint_right.mp hdisj hj])
      have hBS : (∑ i ∈ B, ∑ j ∈ S, w i * W i j * w j) = c * ∑ i ∈ S, ∑ j ∈ B, W i j := by
        rw [← hsymm_SB, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        simp [w, hj, Finset.disjoint_right.mp hdisj hi]; ring
      rw [hSS, hBB, hSB, hBS]; ring
    rw [hq]
    have hdiv : (c ^ 2 * (∑ i ∈ S, ∑ j ∈ S, W i j) + (∑ i ∈ B, ∑ j ∈ B, W i j) +
        c * (2 * ∑ i ∈ S, ∑ j ∈ B, W i j)) / ((m : ℝ) ^ 2) =
        Y_sh + c * Z_sh + c ^ 2 * X_sh := by
      dsimp [X_sh, Y_sh, Z_sh]; ring
    rw [hdiv]
    have hZ : Z_sh = ρ_sh - X_sh - Y_sh := by linarith [htotal]
    rw [hZ]; ring
  -- Upper bound using unshifted fractional cap on A and exact diagonal norm ‖w‖₂²
  have hw_upper : quadForm W w / ((m : ℝ) ^ 2) ≤
      (1 + ε_tilde) * ρ' * u ^ 2 - κ * ρ' * (η + c ^ 2 * (1 - η)) := by
    have hcap_w := hcap w hw_box (by rw [hw_sum]; exact mul_le_mul_of_nonneg_right hu_cap hmpos.le)
    rw [hw_sum] at hcap_w
    rw [quadForm_shiftedMat A lam_plus w, hw_sq_sum]
    have h1 : (quadForm A w - lam_plus * ((m : ℝ) * (η + c ^ 2 * (1 - η)))) / ((m : ℝ) ^ 2) ≤
        ((1 + ε_tilde) * ρ' * (u * (m : ℝ)) ^ 2 -
          lam_plus * ((m : ℝ) * (η + c ^ 2 * (1 - η)))) / ((m : ℝ) ^ 2) := by
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hrhs : ((1 + ε_tilde) * ρ' * (u * (m : ℝ)) ^ 2 -
          lam_plus * ((m : ℝ) * (η + c ^ 2 * (1 - η)))) / ((m : ℝ) ^ 2) =
        (1 + ε_tilde) * ρ' * u ^ 2 - κ * ρ' * (η + c ^ 2 * (1 - η)) := by
      dsimp [κ]; field_simp
    linarith
  -- Combine both sides and apply exact shift cancellation
  have hY_term : (1 - c) * Y_sh ≥ (1 - c) * (-κ * η * ρ') :=
    mul_le_mul_of_nonneg_left hY_ge h1c_pos.le
  have hcomb : c * (1 - c) * X_sh ≥
      c * ρ' - (1 + ε_tilde) * ρ' * u ^ 2 - c * (1 - c) * (1 - η) * κ * ρ' := by
    have hkey : c * (1 - c) * X_sh ≥
        c * ρ_sh + (1 - c) * Y_sh -
          ((1 + ε_tilde) * ρ' * u ^ 2 - κ * ρ' * (η + c ^ 2 * (1 - η))) := by
      linarith [hw_quad_W, hw_upper]
    have hcancel : c * (1 - κ) * ρ' + (1 - c) * (-κ * η * ρ') +
        κ * ρ' * (η + c ^ 2 * (1 - η)) =
        c * ρ' - c * (1 - c) * (1 - η) * κ * ρ' := by ring
    rw [hρ_sh_eq] at hkey
    have hstep : c * ((1 - κ) * ρ') + (1 - c) * (-κ * η * ρ') -
        ((1 + ε_tilde) * ρ' * u ^ 2 - κ * ρ' * (η + c ^ 2 * (1 - η))) =
        c * ρ' - (1 + ε_tilde) * ρ' * u ^ 2 - c * (1 - c) * (1 - η) * κ * ρ' := by
      linarith [hcancel]
    linarith
  -- Divide by c * (1 - c) * (1 - η)^2 * ρ' = (u - η) * (1 - u) * ρ' > 0
  have hden_eq : c * (1 - c) * (1 - η) ^ 2 = (u - η) * (1 - u) := by
    rw [h1c_eq]; dsimp [c]; field_simp
  have hden_pos : 0 < (u - η) * (1 - u) := mul_pos (by linarith) (by linarith)
  rw [hX_eq] at hcomb
  have hcomb' : (u - η) * (1 - u) * shiftedDensity A lam_plus S ≥
      ((u - η) / (1 - η) - (1 + ε_tilde) * u ^ 2) * ρ' -
      (u - η) * (1 - u) / (1 - η) * κ * ρ' := by
    have hlhs : c * (1 - c) * ((1 - η) ^ 2 * shiftedDensity A lam_plus S) =
        (u - η) * (1 - u) * shiftedDensity A lam_plus S := by
      rw [← mul_assoc, hden_eq]
    have hlast : c * (1 - c) * (1 - η) * κ * ρ' = (u - η) * (1 - u) / (1 - η) * κ * ρ' := by
      have : c * (1 - c) * (1 - η) = (u - η) * (1 - u) / (1 - η) := by
        rw [← hden_eq]; field_simp
      rw [this]
    have hrhs_eq : c * ρ' - (1 + ε_tilde) * ρ' * u ^ 2 =
        ((u - η) / (1 - η) - (1 + ε_tilde) * u ^ 2) * ρ' := by
      dsimp [c]; ring
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb' (mul_pos hden_pos hρ'_pos).le
  have hlhs_div : (u - η) * (1 - u) * shiftedDensity A lam_plus S / ((u - η) * (1 - u) * ρ') =
      shiftedDensity A lam_plus S / ρ' :=
    mul_div_mul_left _ _ hden_pos.ne'
  have hrhs_div : (((u - η) / (1 - η) - (1 + ε_tilde) * u ^ 2) * ρ' -
      (u - η) * (1 - u) / (1 - η) * κ * ρ') / ((u - η) * (1 - u) * ρ') =
      ((u - η) / (1 - η) - (1 + ε_tilde) * u ^ 2) / ((u - η) * (1 - u)) - κ / (1 - η) := by
    rw [sub_div]
    have h1 : ((u - η) / (1 - η) - (1 + ε_tilde) * u ^ 2) * ρ' / ((u - η) * (1 - u) * ρ') =
        ((u - η) / (1 - η) - (1 + ε_tilde) * u ^ 2) / ((u - η) * (1 - u)) :=
      mul_div_mul_right _ _ hρ'_pos.ne'
    have h2 : (u - η) * (1 - u) / (1 - η) * κ * ρ' / ((u - η) * (1 - u) * ρ') =
        κ / (1 - η) := by
      have hu_eta_ne : u - η ≠ 0 := (sub_pos.mpr hu_eta).ne'
      have h1u_ne : 1 - u ≠ 0 := (sub_pos.mpr hu_lt1).ne'
      field_simp [hu_eta_ne, h1u_ne, hρ'_pos.ne', h1eta_pos.ne']
    rw [h1, h2]
  linarith

/-- **Lemma 2.1(2) (Negative-Diagonal Shifted Theorem B-W2 — Exact Sharp Bound).**
Covers BOTH `ε̃₀ = 0` (via `u ↑ 1⁻`) and `ε̃₀ > 0` (via optimal `u* = η(1+2τ)/(η+(1+η)τ)`).
Holds whenever `η ≥ γ_cap` (with `γ_cap < 1`). -/
theorem lemma2_1_exact_sharp {m : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (hAnonneg : ∀ i j, 0 ≤ A i j)
    (lam_plus γ_cap ε_tilde : ℝ) (hlam : 0 ≤ lam_plus) (hε_tilde : 0 ≤ ε_tilde)
    (ρ' : ℝ) (hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, A i j) / ((m : ℝ) ^ 2))
    (hρ'_pos : 0 < ρ')
    (hcap : HasFractionalCap A γ_cap ((1 + ε_tilde) * ρ'))
    (S : Finset (Fin m)) (hS_pos : 0 < S.card) (hS_lt : S.card < m)
    (hη_ge_cap : γ_cap ≤ 1 - (S.card : ℝ) / (m : ℝ)) :
    let η : ℝ := 1 - (S.card : ℝ) / (m : ℝ)
    let κ : ℝ := lam_plus / ((m : ℝ) * ρ')
    let τ : ℝ := ε_tilde + Real.sqrt (ε_tilde * (1 + ε_tilde))
    shiftedDensity A lam_plus S / ρ' ≥
      1 - (η ^ 2 + 2 * η * τ) / ((1 - η) ^ 2) - κ / (1 - η) := by
  intro η κ τ
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by positivity
  have h1eta_eq : 1 - η = (S.card : ℝ) / (m : ℝ) := by dsimp [η]; ring
  have h1eta_pos : 0 < 1 - η := by rw [h1eta_eq]; exact div_pos hSpos hmpos
  have heta_pos : 0 < η := by
    have : (S.card : ℝ) < (m : ℝ) := by exact_mod_cast hS_lt
    dsimp [η]
    have : (S.card : ℝ) / (m : ℝ) < 1 := (div_lt_one hmpos).mpr this
    linarith
  rcases hε_tilde.eq_or_lt with hε0 | hεpos
  · -- Case ε̃₀ = 0: τ = 0, take u ↑ 1⁻ in Master Family
    subst hε0
    have hτ0 : τ = 0 := by simp [τ]
    rw [hτ0]
    by_contra hlt
    push Not at hlt
    set δ : ℝ := (1 - (η ^ 2 + 2 * η * 0) / ((1 - η) ^ 2) - κ / (1 - η)) -
        shiftedDensity A lam_plus S / ρ'
    have hδ_pos : 0 < δ := by linarith
    -- Pick u ∈ (η, 1) close enough to 1 so that η^2 (1 - u) / ((1 - η)^2 (u - η)) < δ
    set u : ℝ := max ((1 + η) / 2) (1 - δ * (1 - η) ^ 3 / (4 * η ^ 2))
    have hu_gt_mid : (1 + η) / 2 ≤ u := le_max_left _ _
    have hu_eta : η < u := by linarith
    have hu_cap : γ_cap ≤ u := le_trans hη_ge_cap hu_eta.le
    have hdiff_pos : 0 < δ * (1 - η) ^ 3 / (4 * η ^ 2) := by positivity
    have hu_lt1 : u < 1 := max_lt (by linarith) (by linarith)
    have hmaster := lemma2_1_master_family hm A hAsymm hAnonneg lam_plus γ_cap 0 hlam
      ρ' hρ'_def hρ'_pos hcap S hS_pos hS_lt u hu_eta hu_cap hu_lt1
    have halg : ((u - η) / (1 - η) - (1 + 0) * u ^ 2) / ((u - η) * (1 - u)) =
        1 - η ^ 2 / (1 - η) ^ 2 - η ^ 2 * (1 - u) / ((1 - η) ^ 2 * (u - η)) := by
      have h1 : 1 - η ≠ 0 := h1eta_pos.ne'
      have h2 : u - η ≠ 0 := (sub_pos.mpr hu_eta).ne'
      have h3 : 1 - u ≠ 0 := (sub_pos.mpr hu_lt1).ne'
      field_simp
      ring
    have herr_lt : η ^ 2 * (1 - u) / ((1 - η) ^ 2 * (u - η)) < δ := by
      have h1u : 1 - u ≤ δ * (1 - η) ^ 3 / (4 * η ^ 2) := by
        have : 1 - δ * (1 - η) ^ 3 / (4 * η ^ 2) ≤ u := le_max_right _ _
        linarith
      have hueta : (1 - η) / 2 ≤ u - η := by linarith
      have hden_pos : 0 < (1 - η) ^ 2 * (u - η) := mul_pos (sq_pos_of_pos h1eta_pos) (by linarith)
      rw [div_lt_iff₀ hden_pos]
      have hnum : η ^ 2 * (1 - u) ≤ δ * (1 - η) ^ 3 / 4 := by
        have hmul := mul_le_mul_of_nonneg_left h1u (sq_nonneg η)
        have hsimp : η ^ 2 * (δ * (1 - η) ^ 3 / (4 * η ^ 2)) = δ * (1 - η) ^ 3 / 4 := by
          field_simp
        linarith
      have hden_lb : δ * (1 - η) ^ 3 / 2 ≤ δ * ((1 - η) ^ 2 * (u - η)) := by
        have hmul := mul_le_mul_of_nonneg_left hueta (mul_pos hδ_pos (sq_pos_of_pos h1eta_pos)).le
        nlinarith
      have hstrict : δ * (1 - η) ^ 3 / 4 < δ * (1 - η) ^ 3 / 2 := by
        have : 0 < δ * (1 - η) ^ 3 := by positivity
        linarith
      linarith
    have hzero : η ^ 2 + 2 * η * 0 = η ^ 2 := by ring
    dsimp only at hmaster
    rw [halg] at hmaster
    dsimp [δ] at herr_lt
    rw [hzero] at herr_lt
    linarith
  · -- Case ε̃₀ > 0: τ > 0, plug optimal u* = η(1+2τ)/(η + (1+η)τ) into Master Family
    have hsqrt_pos : 0 < Real.sqrt (ε_tilde * (1 + ε_tilde)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hτ_pos : 0 < τ := by dsimp [τ]; linarith
    have hτ_id : (1 + τ) ^ 2 = (1 + ε_tilde) * (1 + 2 * τ) := by
      have hsq : Real.sqrt (ε_tilde * (1 + ε_tilde)) ^ 2 = ε_tilde * (1 + ε_tilde) :=
        Real.sq_sqrt (by positivity)
      dsimp [τ]
      nlinarith [hsq]
    set D : ℝ := η + (1 + η) * τ
    have hD_pos : 0 < D := by dsimp [D]; positivity
    set ustar : ℝ := η * (1 + 2 * τ) / D
    have hustar_sub_eta : ustar - η = η * (1 - η) * (1 + τ) / D := by
      dsimp [ustar, D]; field_simp; ring
    have h1_sub_ustar : 1 - ustar = (1 - η) * τ / D := by
      dsimp [ustar, D]; field_simp; ring
    have hu_eta : η < ustar := by
      have : 0 < ustar - η := by rw [hustar_sub_eta]; positivity
      linarith
    have hu_cap : γ_cap ≤ ustar := le_trans hη_ge_cap hu_eta.le
    have hu_lt1 : ustar < 1 := by
      have : 0 < 1 - ustar := by rw [h1_sub_ustar]; positivity
      linarith
    have hmaster := lemma2_1_master_family hm A hAsymm hAnonneg lam_plus γ_cap ε_tilde hlam
      ρ' hρ'_def hρ'_pos hcap S hS_pos hS_lt ustar hu_eta hu_cap hu_lt1
    have halg : ((ustar - η) / (1 - η) - (1 + ε_tilde) * ustar ^ 2) /
        ((ustar - η) * (1 - ustar)) = 1 - (η ^ 2 + 2 * η * τ) / (1 - η) ^ 2 := by
      have h1 : 1 - η ≠ 0 := h1eta_pos.ne'
      have h2 : ustar - η ≠ 0 := (sub_pos.mpr hu_eta).ne'
      have h3 : 1 - ustar ≠ 0 := (sub_pos.mpr hu_lt1).ne'
      have h4 : D ≠ 0 := hD_pos.ne'
      have h5 : 1 + 2 * τ ≠ 0 := by linarith
      have h1e : 1 + ε_tilde = (1 + τ) ^ 2 / (1 + 2 * τ) := by
        rw [eq_div_iff h5]; linarith
      rw [h1e, hustar_sub_eta, h1_sub_ustar]
      dsimp [ustar, D]
      field_simp
      ring
    linarith

/-- **Lemma 2.1(3) (Unconditional Closed-Form for All `η ∈ [0, 1/3]`).**
Whenever `γ_cap ≤ 1/2` and `η = 1 - |S|/m ∈ [0, 1/3]` (including `η = 0` and `η < γ_cap`),
`d_sh(S) / ρ' ≥ 1 - 2 (η/(1-η))^2 - ε̃₀ ((1+η)/(1-η))^2 - κ/(1-η)`. -/
theorem lemma2_1_unconditional_closed_form {m : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (hAnonneg : ∀ i j, 0 ≤ A i j)
    (lam_plus γ_cap ε_tilde : ℝ) (hlam : 0 ≤ lam_plus) (hε_tilde : 0 ≤ ε_tilde)
    (hγ_half : γ_cap ≤ 1 / 2)
    (ρ' : ℝ) (hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, A i j) / ((m : ℝ) ^ 2))
    (hρ'_pos : 0 < ρ')
    (hcap : HasFractionalCap A γ_cap ((1 + ε_tilde) * ρ'))
    (S : Finset (Fin m)) (hS_pos : 0 < S.card)
    (hη_le : 1 - (S.card : ℝ) / (m : ℝ) ≤ 1 / 3) :
    let η : ℝ := 1 - (S.card : ℝ) / (m : ℝ)
    let κ : ℝ := lam_plus / ((m : ℝ) * ρ')
    shiftedDensity A lam_plus S / ρ' ≥
      1 - 2 * (η / (1 - η)) ^ 2 - ε_tilde * ((1 + η) / (1 - η)) ^ 2 - κ / (1 - η) := by
  intro η κ
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hS_le : S.card ≤ m := by
    have := Finset.card_le_univ S
    rwa [Fintype.card_fin] at this
  rcases hS_le.eq_or_lt with hSm | hS_lt
  · -- Case η = 0 (S = univ)
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by rwa [Fintype.card_fin])
    have heta0 : η = 0 := by
      dsimp [η]; rw [hSm, div_self hmpos.ne']; ring
    have hd_eq : shiftedDensity A lam_plus S / ρ' = 1 - κ := by
      rw [hS_univ]
      dsimp [shiftedDensity, κ]
      rw [sum_shiftedMat_eq A lam_plus Finset.univ, Finset.card_univ, Fintype.card_fin]
      have hsumA : (∑ i : Fin m, ∑ j : Fin m, A i j) = ρ' * (m : ℝ) ^ 2 := by
        rw [hρ'_def]; field_simp
      rw [hsumA]
      field_simp
    rw [hd_eq, heta0]
    norm_num
    linarith
  · -- Case η ∈ (0, 1/3]: apply Master Family at u = (1 + η) / 2
    have h1eta_eq : 1 - η = (S.card : ℝ) / (m : ℝ) := by dsimp [η]; ring
    have h1eta_pos : 0 < 1 - η := by
      rw [h1eta_eq]; exact div_pos (by positivity) hmpos
    have heta_pos : 0 < η := by
      have : (S.card : ℝ) < (m : ℝ) := by exact_mod_cast hS_lt
      dsimp [η]
      have : (S.card : ℝ) / (m : ℝ) < 1 := (div_lt_one hmpos).mpr this
      linarith
    set u : ℝ := (1 + η) / 2
    have hu_eta : η < u := by dsimp [u]; linarith
    have hu_cap : γ_cap ≤ u := by dsimp [u]; linarith
    have hu_lt1 : u < 1 := by dsimp [u]; linarith
    have hmaster := lemma2_1_master_family hm A hAsymm hAnonneg lam_plus γ_cap ε_tilde hlam
      ρ' hρ'_def hρ'_pos hcap S hS_pos hS_lt u hu_eta hu_cap hu_lt1
    have halg : ((u - η) / (1 - η) - (1 + ε_tilde) * u ^ 2) / ((u - η) * (1 - u)) =
        1 - 2 * (η / (1 - η)) ^ 2 - ε_tilde * ((1 + η) / (1 - η)) ^ 2 := by
      have hu1 : u - η = (1 - η) / 2 := by dsimp [u]; ring
      have hu2 : 1 - u = (1 - η) / 2 := by dsimp [u]; ring
      rw [hu1, hu2]
      dsimp [u]
      have h1 : 1 - η ≠ 0 := h1eta_pos.ne'
      field_simp [h1]
      ring
    dsimp only at hmaster
    linarith

/-- Monotonicity of the closed-form lower bound of Lemma 2.1(3) on `[0, 1)`. -/
lemma lemma2_1_closed_form_anti {ε_tilde κ η₁ η₂ : ℝ}
    (hε : 0 ≤ ε_tilde) (hκ : 0 ≤ κ)
    (hη₁ : 0 ≤ η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1) :
    1 - 2 * (η₂ / (1 - η₂)) ^ 2 - ε_tilde * ((1 + η₂) / (1 - η₂)) ^ 2 - κ / (1 - η₂) ≤
    1 - 2 * (η₁ / (1 - η₁)) ^ 2 - ε_tilde * ((1 + η₁) / (1 - η₁)) ^ 2 - κ / (1 - η₁) := by
  have h1 : 0 < 1 - η₂ := by linarith
  have h2 : 0 < 1 - η₁ := by linarith
  have h12 : 1 - η₂ ≤ 1 - η₁ := by linarith
  have ha : η₁ / (1 - η₁) ≤ η₂ / (1 - η₂) := by
    rw [div_le_div_iff₀ h2 h1]; nlinarith
  have ha0 : 0 ≤ η₁ / (1 - η₁) := div_nonneg hη₁ h2.le
  have ha_sq : (η₁ / (1 - η₁)) ^ 2 ≤ (η₂ / (1 - η₂)) ^ 2 := by nlinarith
  have hb : (1 + η₁) / (1 - η₁) ≤ (1 + η₂) / (1 - η₂) := by
    rw [div_le_div_iff₀ h2 h1]; nlinarith
  have hb0 : 0 ≤ (1 + η₁) / (1 - η₁) := div_nonneg (by linarith) h2.le
  have hb_sq : ((1 + η₁) / (1 - η₁)) ^ 2 ≤ ((1 + η₂) / (1 - η₂)) ^ 2 := by nlinarith
  have hc : κ / (1 - η₁) ≤ κ / (1 - η₂) := by
    rw [div_le_div_iff₀ h2 h1]; nlinarith
  nlinarith

end Lemma2_1

end SpectralAKS
