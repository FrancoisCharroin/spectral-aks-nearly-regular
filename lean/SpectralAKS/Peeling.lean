import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SpectralAKS.ShiftedBW2

/-!
# Step 2 (Part B): Perturbed One-Sided Spectral Peeling & Shift Removal (Theorem 2.2)

Formalizes **Theorem 2.2 (Shifted Corollary B1c-SI & Shift Removal)** from `PROOFS_SPECTRAL_AKS.md`:
- Constant-mass box polytope `boxPolytope U α` and concave quadratic energy `F_sh`.
- Compactness (`boxPolytope_isCompact`) and global maximizer existence (`exists_maximizer_F_sh`)
  via `IsCompact.exists_isMaxOn`.
- First-principles directional-derivative KKT (`kkt_optimality`) with canonical threshold
  `μ = min_{I_{>0}} d_i` and excess identity (2.1).
- Universal concave linear descent (2.2) (`concave_peeling_descent`), uniform strict energy
  positivity (2.3)–(2.5) from Lemma 2.1(3), complete Case B elimination (`H_{r+1} < 0`),
  Case A exponential decay (2.6), halting contradiction (2.7) vs (2.8) via Lemma 2.1(2),
  guaranteed shifted degree floor `μ_sh > 0.571 * α * ρ' * m > (1/2) * α * (m - 1) * p'`,
  and exact shift removal (`theorem2_2_shift_removal`) under `κ ≤ (1/120) * (ε')^(3/2)`.
-/

open Finset BigOperators

namespace SpectralAKS

section PolytopeAndKKT

variable {m : ℕ}

/-- Constant-mass box polytope `P(U, α) = {w ∈ [0,1]^m : supp(w) ⊆ U, ∑ w_i = α m}`. -/
def boxPolytope (U : Finset (Fin m)) (α : ℝ) : Set (Fin m → ℝ) :=
  {w | (∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) ∧
       (∀ i : Fin m, i ∉ U → w i = 0) ∧
       (∑ i : Fin m, w i) = α * (m : ℝ)}

/-- Shifted concave quadratic energy `F_sh(w) = (1 / (2 m^2)) wᵀ W_sh w`. -/
noncomputable def F_sh (A : Fin m → Fin m → ℝ) (lam_plus : ℝ) (w : Fin m → ℝ) : ℝ :=
  quadForm (shiftedMat A lam_plus) w / (2 * (m : ℝ) ^ 2)

/-- `boxPolytope U α` is compact (closed subset of `[0,1]^m`). -/
lemma boxPolytope_isCompact (U : Finset (Fin m)) (α : ℝ) :
    IsCompact (boxPolytope U α) := by
  have hcube : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : boxPolytope U α ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    exact hw.1 i
  have hclosed1 : IsClosed {w : Fin m → ℝ | ∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1} := by
    have : {w : Fin m → ℝ | ∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1} =
        ⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i ∧ w i ≤ 1} := by ext w; simp
    rw [this]
    refine isClosed_iInter (fun i => ?_)
    exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  have hclosed2 : IsClosed {w : Fin m → ℝ | ∀ i : Fin m, i ∉ U → w i = 0} := by
    have : {w : Fin m → ℝ | ∀ i : Fin m, i ∉ U → w i = 0} =
        ⋂ i : Fin m, ⋂ _ : i ∉ U, {w : Fin m → ℝ | w i = 0} := by ext w; simp
    rw [this]
    exact isClosed_iInter (fun i => isClosed_iInter (fun _ =>
      isClosed_eq (continuous_apply i) continuous_const))
  have hclosed3 : IsClosed {w : Fin m → ℝ | (∑ i : Fin m, w i) = α * (m : ℝ)} :=
    isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)) continuous_const
  have hclosed : IsClosed (boxPolytope U α) := by
    have hEq : boxPolytope U α =
        ({w : Fin m → ℝ | ∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1} ∩
         {w : Fin m → ℝ | ∀ i : Fin m, i ∉ U → w i = 0}) ∩
        {w : Fin m → ℝ | (∑ i : Fin m, w i) = α * (m : ℝ)} := by
      ext w; simp only [boxPolytope, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [hEq]
    exact (hclosed1.inter hclosed2).inter hclosed3
  exact hcube.of_isClosed_subset hclosed hsub

/-- `boxPolytope U α` is nonempty whenever `0 ≤ α` and `α m ≤ |U|` (via the uniform vector). -/
lemma boxPolytope_nonempty (U : Finset (Fin m)) (α : ℝ) (hα : 0 ≤ α)
    (hU_pos : 0 < U.card) (hU : α * (m : ℝ) ≤ (U.card : ℝ)) :
    (boxPolytope U α).Nonempty := by
  classical
  have hUpos_r : (0 : ℝ) < (U.card : ℝ) := by positivity
  let v : Fin m → ℝ := fun i => if i ∈ U then α * (m : ℝ) / (U.card : ℝ) else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i; dsimp [v]; split_ifs
    · exact ⟨div_nonneg (mul_nonneg hα (Nat.cast_nonneg _)) hUpos_r.le,
             (div_le_one hUpos_r).mpr hU⟩
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro i hi; simp [v, hi]
  · have hsum : ∑ i : Fin m, v i = ∑ i ∈ U, (α * (m : ℝ) / (U.card : ℝ)) := by
      dsimp [v]
      rw [← Finset.sum_filter (p := fun i => i ∈ U)]
      simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    field_simp

/-- Evaluation of `F_sh` on the uniform vector `(α m / |U|) 1_U` equals `(1/2) α^2 d_sh(U)`. -/
lemma F_sh_uniform_eq (A : Fin m → Fin m → ℝ) (lam_plus α : ℝ)
    (U : Finset (Fin m)) (hm : 0 < m) (hU_pos : 0 < U.card) :
    let v : Fin m → ℝ := fun i => if i ∈ U then α * (m : ℝ) / (U.card : ℝ) else 0
    F_sh A lam_plus v = (1 / 2) * α ^ 2 * shiftedDensity A lam_plus U := by
  classical
  intro v
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by positivity
  set c : ℝ := α * (m : ℝ) / (U.card : ℝ)
  have hq : quadForm (shiftedMat A lam_plus) v =
      c ^ 2 * ∑ i ∈ U, ∑ j ∈ U, shiftedMat A lam_plus i j := by
    unfold quadForm
    have houter : ∀ i : Fin m,
        (∑ j : Fin m, v i * shiftedMat A lam_plus i j * v j) =
        if i ∈ U then c ^ 2 * ∑ j ∈ U, shiftedMat A lam_plus i j else 0 := by
      intro i
      by_cases hi : i ∈ U
      · simp only [hi, ↓reduceIte]
        have hinner : ∀ j : Fin m,
            v i * shiftedMat A lam_plus i j * v j =
            if j ∈ U then c ^ 2 * shiftedMat A lam_plus i j else 0 := by
          intro j; dsimp [v, c]
          by_cases hj : j ∈ U
          · simp [hi, hj]; ring
          · simp [hi, hj]
        simp_rw [hinner]
        rw [← Finset.sum_filter (p := fun j => j ∈ U)]
        simp [Finset.mul_sum]
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero (fun j _ => by simp [v, hi])
    simp_rw [houter]
    rw [← Finset.sum_filter (p := fun i => i ∈ U)]
    simp [Finset.mul_sum]
  unfold F_sh shiftedDensity
  rw [hq]
  dsimp [c]
  field_simp

/-- `F_sh` is continuous on `Fin m → ℝ`. -/
lemma continuous_F_sh (A : Fin m → Fin m → ℝ) (lam_plus : ℝ) :
    Continuous (F_sh A lam_plus) := by
  unfold F_sh quadForm
  refine Continuous.div_const ?_ _
  refine continuous_finsetSum Finset.univ (fun i _ => ?_)
  refine continuous_finsetSum Finset.univ (fun j _ => ?_)
  exact ((continuous_apply i).mul continuous_const).mul (continuous_apply j)

/-- Existence of a global maximizer of `F_sh` on `boxPolytope U α`. -/
lemma exists_maximizer_F_sh (A : Fin m → Fin m → ℝ) (lam_plus : ℝ)
    (U : Finset (Fin m)) (α : ℝ) (hα : 0 ≤ α)
    (hU_pos : 0 < U.card) (hU : α * (m : ℝ) ≤ (U.card : ℝ)) :
    ∃ w ∈ boxPolytope U α, IsMaxOn (F_sh A lam_plus) (boxPolytope U α) w :=
  (boxPolytope_isCompact U α).exists_isMaxOn (boxPolytope_nonempty U α hα hU_pos hU)
    (continuous_F_sh A lam_plus).continuousOn

/-- Exact quadratic expansion `(w')ᵀ W w' - wᵀ W w = 2 ∑_i (W w)_i (w'_i - w_i) + (w'-w)ᵀ W (w'-w)`. -/
lemma quadForm_sub_eq (W : Fin m → Fin m → ℝ) (hWsymm : IsSymmMat W) (w w' : Fin m → ℝ) :
    quadForm W w' - quadForm W w =
      2 * (∑ i : Fin m, matVec W w i * (w' i - w i)) +
      quadForm W (fun i => w' i - w i) := by
  unfold quadForm matVec
  have h1 : ∀ i : Fin m,
      (∑ j : Fin m, w' i * W i j * w' j) - (∑ j : Fin m, w i * W i j * w j) =
      (∑ j : Fin m, (w' i - w i) * W i j * w j) +
      (∑ j : Fin m, w i * W i j * (w' j - w j)) +
      (∑ j : Fin m, (w' i - w i) * W i j * (w' j - w j)) := by
    intro i
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => h1 i),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcross : (∑ i : Fin m, ∑ j : Fin m, w i * W i j * (w' j - w j)) =
      ∑ i : Fin m, ∑ j : Fin m, (w' i - w i) * W i j * w j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hWsymm j i]; ring
  have hlin : (∑ i : Fin m, ∑ j : Fin m, (w' i - w i) * W i j * w j) =
      ∑ i : Fin m, (∑ j : Fin m, W i j * w j) * (w' i - w i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hcross, hlin]; ring

/-- Concavity inequality for `F_sh` on equal-mass vectors under `OneSidedSpectralBound A lam_plus`. -/
lemma F_sh_concavity (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (lam_plus : ℝ)
    (hspec : OneSidedSpectralBound A lam_plus) (hm : 0 < m)
    (w w' : Fin m → ℝ) (hmass : ∑ i : Fin m, w' i = ∑ i : Fin m, w i) :
    F_sh A lam_plus w' - F_sh A lam_plus w ≤
      (∑ i : Fin m, (matVec (shiftedMat A lam_plus) w i / (m : ℝ)) * (w' i - w i)) / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  set W := shiftedMat A lam_plus
  have hWsymm : IsSymmMat W := shiftedMat_symm A lam_plus hAsymm
  have hu_orth : ∑ i : Fin m, (w' i - w i) = 0 := by
    rw [Finset.sum_sub_distrib, hmass, sub_self]
  have hu_nonpos : quadForm W (fun i => w' i - w i) ≤ 0 :=
    quadForm_shiftedMat_nonpos_on_orth A lam_plus hspec _ hu_orth
  have hexp := quadForm_sub_eq W hWsymm w w'
  have hnum : quadForm W w' - quadForm W w ≤ 2 * ∑ i : Fin m, matVec W w i * (w' i - w i) := by
    linarith
  unfold F_sh
  rw [← sub_div]
  have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2)
  have hrhs : (2 * ∑ i : Fin m, matVec W w i * (w' i - w i)) / (2 * (m : ℝ) ^ 2) =
      (∑ i : Fin m, (matVec W w i / (m : ℝ)) * (w' i - w i)) / (m : ℝ) := by
    have hpull : (∑ i : Fin m, (matVec W w i / (m : ℝ)) * (w' i - w i)) =
        (∑ i : Fin m, matVec W w i * (w' i - w i)) / (m : ℝ) := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hpull]; field_simp
  linarith

/-- **Step 2.2.1 (First-Principles Directional-Derivative KKT on `P(U, α)`).**
For any global maximizer `w` of `F_sh` on `P(U, α)` with `0 < α m < |U|`, define normalized
shifted degrees `d_i = (W_sh w)_i / m` and canonical threshold `μ = min_{i ∈ U, w_i > 0} d_i`.
Then:
1. `w_i > 0 → d_i ≥ μ` and `w_j < 1 → d_j ≤ μ` (for all `i, j ∈ U`);
2. Strict saturation: `i ∈ U ∧ d_i > μ → w_i = 1`, hence `|T| ≤ α m`;
3. Excess identity (2.1): `(1/m) ∑_{i ∈ T} (d_i - μ) = 2 F_sh(w) - α μ`. -/
lemma kkt_optimality (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (lam_plus : ℝ)
    (hm : 0 < m) (U : Finset (Fin m)) (α : ℝ) (hα_pos : 0 < α)
    (_hU_gt : α * (m : ℝ) < (U.card : ℝ))
    (w : Fin m → ℝ) (hw : w ∈ boxPolytope U α)
    (hmax : IsMaxOn (F_sh A lam_plus) (boxPolytope U α) w) :
    let d : Fin m → ℝ := fun i => matVec (shiftedMat A lam_plus) w i / (m : ℝ)
    ∃ μ : ℝ,
      (∀ i ∈ U, 0 < w i → μ ≤ d i) ∧
      (∀ j ∈ U, w j < 1 → d j ≤ μ) ∧
      (∀ i ∈ U, μ < d i → w i = 1) ∧
      (((U.filter (fun i => μ < d i)).card : ℝ) ≤ α * (m : ℝ)) ∧
      ((∑ i ∈ U.filter (fun i => μ < d i), (d i - μ)) / (m : ℝ) =
        2 * F_sh A lam_plus w - α * μ) := by
  classical
  intro d
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  set W := shiftedMat A lam_plus
  have hWsymm : IsSymmMat W := shiftedMat_symm A lam_plus hAsymm
  have hw_sumU : ∑ i ∈ U, w i = α * (m : ℝ) := by
    have hsplit : ∑ i : Fin m, w i = (∑ i ∈ U, w i) + (∑ i ∈ Finset.univ \ U, w i) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    have hzero : ∑ i ∈ Finset.univ \ U, w i = 0 :=
      Finset.sum_eq_zero (fun i hi => hw.2.1 i (Finset.mem_sdiff.mp hi).2)
    linarith [hw.2.2]
  -- Active set I_pos = {i ∈ U : w_i > 0} is nonempty
  let I_pos : Finset (Fin m) := U.filter (fun i => 0 < w i)
  have hI_pos_ne : I_pos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ i ∈ U, w i = 0 := by
      intro i hi
      have hnot : i ∉ I_pos := by rw [hemp]; exact Finset.notMem_empty i
      have hle : ¬ 0 < w i := fun hpos => hnot (Finset.mem_filter.mpr ⟨hi, hpos⟩)
      linarith [(hw.1 i).1]
    have hsum0 : ∑ i ∈ U, w i = 0 := Finset.sum_eq_zero hall0
    have hαm : 0 < α * (m : ℝ) := mul_pos hα_pos hmpos
    linarith
  -- Key directional-derivative inequality: ∀ i ∈ I_pos, ∀ j ∈ U with w_j < 1, d j ≤ d i
  have hdir : ∀ i ∈ I_pos, ∀ j ∈ U, w j < 1 → d j ≤ d i := by
    intro i hi j hj hwj_lt
    rcases Finset.mem_filter.mp hi with ⟨hiU, hwi_pos⟩
    by_cases hij : i = j
    · subst hij; exact le_refl _
    · by_contra hgt
      push Not at hgt
      -- Define perturbation w(t) = w - t e_i + t e_j
      let u : Fin m → ℝ := fun k => (if k = j then 1 else 0) - (if k = i then 1 else 0)
      set c_ij : ℝ := quadForm W u
      set t : ℝ := min (min (w i) (1 - w j)) ((m : ℝ) * (d j - d i) / (|c_ij| + 1))
      have ht_pos : 0 < t := by
        refine lt_min (lt_min hwi_pos (by linarith)) ?_
        have hnum : 0 < (m : ℝ) * (d j - d i) := mul_pos hmpos (by linarith)
        have hden : 0 < |c_ij| + 1 := by positivity
        exact div_pos hnum hden
      have ht_le_wi : t ≤ w i := le_trans (min_le_left _ _) (min_le_left _ _)
      have ht_le_1wj : t ≤ 1 - w j := le_trans (min_le_left _ _) (min_le_right _ _)
      have ht_le_quad : t ≤ (m : ℝ) * (d j - d i) / (|c_ij| + 1) := min_le_right _ _
      let wt : Fin m → ℝ := fun k => w k + t * u k
      have hwt_mem : wt ∈ boxPolytope U α := by
        refine ⟨?_, ?_, ?_⟩
        · intro k
          by_cases hkj : k = j
          · have hji : j ≠ i := Ne.symm hij
            have hval : wt k = w j + t := by rw [hkj]; simp [wt, u, hji]
            rw [hval]; exact ⟨by linarith [(hw.1 j).1], by linarith⟩
          · by_cases hki : k = i
            · have hval : wt k = w i - t := by rw [hki]; simp [wt, u, hij]; ring
              rw [hval]; exact ⟨by linarith, by linarith [(hw.1 i).2]⟩
            · have hval : wt k = w k := by simp [wt, u, hkj, hki]
              rw [hval]; exact hw.1 k
        · intro k hk
          have hkj : k ≠ j := fun h => hk (h ▸ hj)
          have hki : k ≠ i := fun h => hk (h ▸ hiU)
          simp [wt, u, hkj, hki, hw.2.1 k hk]
        · have hsum_u : ∑ k : Fin m, u k = 0 := by
            simp [u, Finset.sum_sub_distrib]
          calc ∑ k : Fin m, wt k = (∑ k : Fin m, w k) + t * ∑ k : Fin m, u k := by
                simp only [wt, Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = α * (m : ℝ) := by rw [hsum_u, hw.2.2]; ring
      have hopt : F_sh A lam_plus wt ≤ F_sh A lam_plus w := hmax hwt_mem
      have hexp := quadForm_sub_eq W hWsymm w wt
      have hdiff : (fun k => wt k - w k) = fun k => t * u k := by
        funext k; simp [wt]
      have hlin : ∑ k : Fin m, matVec W w k * (wt k - w k) =
          t * (m : ℝ) * (d j - d i) := by
        have hterm : ∀ k : Fin m, matVec W w k * (wt k - w k) =
            t * (if k = j then matVec W w j else 0) - t * (if k = i then matVec W w i else 0) := by
          intro k
          have hsub : wt k - w k = t * u k := by simp [wt]
          rw [hsub]
          dsimp [u]
          by_cases hkj : k = j
          · subst hkj; simp [Ne.symm hij]; ring
          · by_cases hki : k = i
            · subst hki; simp [hij]; ring
            · simp [hkj, hki]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp [d, W]
        field_simp
      have hquad_u : quadForm W (fun k => wt k - w k) = t ^ 2 * c_ij := by
        rw [hdiff]
        unfold c_ij quadForm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => by ring)
      have hnonpos : 2 * (t * (m : ℝ) * (d j - d i)) + t ^ 2 * c_ij ≤ 0 := by
        have hF : quadForm W wt - quadForm W w ≤ 0 := by
          unfold F_sh at hopt
          have hden : 0 < 2 * (m : ℝ) ^ 2 := by positivity
          have : quadForm W wt ≤ quadForm W w := (div_le_div_iff_of_pos_right hden).mp hopt
          linarith
        linarith [hexp, hlin, hquad_u]
      -- Divide by t > 0: 2 m (d j - d i) + t * c_ij ≤ 0, contradicting |t * c_ij| ≤ m (d j - d i)
      have hdiv_t : 2 * (m : ℝ) * (d j - d i) + t * c_ij ≤ 0 := by
        nlinarith
      have htc_bound : t * |c_ij| ≤ (m : ℝ) * (d j - d i) := by
        have h1 : t * (|c_ij| + 1) ≤ (m : ℝ) * (d j - d i) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < |c_ij| + 1)).mp ht_le_quad
        nlinarith
      have hneg : -(t * |c_ij|) ≤ t * c_ij := by
        have := neg_abs_le c_ij
        nlinarith
      have hstrict : 0 < (m : ℝ) * (d j - d i) := mul_pos hmpos (by linarith)
      linarith
  -- Canonical KKT threshold μ = min_{i ∈ I_pos} d_i
  let img := I_pos.image d
  have himg_ne : img.Nonempty := hI_pos_ne.image d
  let μ : ℝ := img.min' himg_ne
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) w_i > 0 → μ ≤ d_i
    intro i hiU hwi
    exact Finset.min'_le img (d i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiU, hwi⟩, rfl⟩)
  · -- (1b) w_j < 1 → d_j ≤ μ
    intro j hjU hwj
    have hmem : μ ∈ img := Finset.min'_mem img himg_ne
    rcases Finset.mem_image.mp hmem with ⟨i, hiI, hdi⟩
    rw [← hdi]
    exact hdir i hiI j hjU hwj
  · -- (2a) d_i > μ → w_i = 1
    intro i hiU hdi
    by_contra hne
    have hwlt : w i < 1 := lt_of_le_of_ne (hw.1 i).2 hne
    have hmem : μ ∈ img := Finset.min'_mem img himg_ne
    rcases Finset.mem_image.mp hmem with ⟨k, hkI, hdk⟩
    have hle := hdir k hkI i hiU hwlt
    linarith
  · -- (2b) |T| ≤ α m
    let T := U.filter (fun i => μ < d i)
    have hT_sub : T ⊆ U := Finset.filter_subset _ U
    have hT_one : ∀ i ∈ T, w i = 1 := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiU, hdi⟩
      by_contra hne
      have hwlt : w i < 1 := lt_of_le_of_ne (hw.1 i).2 hne
      have hmem : μ ∈ img := Finset.min'_mem img himg_ne
      rcases Finset.mem_image.mp hmem with ⟨k, hkI, hdk⟩
      linarith [hdir k hkI i hiU hwlt]
    calc (T.card : ℝ) = ∑ i ∈ T, (1 : ℝ) := by simp
      _ = ∑ i ∈ T, w i := Finset.sum_congr rfl (fun i hi => (hT_one i hi).symm)
      _ ≤ ∑ i ∈ U, w i := Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun i _ _ => (hw.1 i).1)
      _ = α * (m : ℝ) := hw_sumU
  · -- (3) Excess identity (2.1): (1/m) ∑_{i ∈ T} (d_i - μ) = 2 F_sh(w) - α μ
    let T := U.filter (fun i => μ < d i)
    have hterm_eq : ∀ i ∈ U, w i * (d i - μ) = if i ∈ T then d i - μ else 0 := by
      intro i hiU
      by_cases hgt : μ < d i
      · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hiU, hgt⟩
        have hwi1 : w i = 1 := by
          by_contra hne
          have hwlt : w i < 1 := lt_of_le_of_ne (hw.1 i).2 hne
          have hmem : μ ∈ img := Finset.min'_mem img himg_ne
          rcases Finset.mem_image.mp hmem with ⟨k, hkI, hdk⟩
          linarith [hdir k hkI i hiU hwlt]
        simp [hiT, hwi1]
      · have hiT : i ∉ T := fun h => hgt (Finset.mem_filter.mp h).2
        simp only [hiT, ↓reduceIte]
        rcases (hw.1 i).1.eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul]
        · have hge : μ ≤ d i :=
            Finset.min'_le img (d i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiU, hpos⟩, rfl⟩)
          have heq : d i = μ := le_antisymm (not_lt.mp hgt) hge
          rw [heq, sub_self, mul_zero]
    have hsumT : ∑ i ∈ T, (d i - μ) = ∑ i ∈ U, w i * (d i - μ) := by
      rw [Finset.sum_congr rfl hterm_eq]
      rw [← Finset.sum_filter (p := fun i => i ∈ T)]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp [T]
    have hsum_all : ∑ i ∈ U, w i * d i = ∑ i : Fin m, w i * d i := by
      have hsplit : ∑ i : Fin m, w i * d i =
          (∑ i ∈ U, w i * d i) + (∑ i ∈ Finset.univ \ U, w i * d i) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
      have hzero : ∑ i ∈ Finset.univ \ U, w i * d i = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hw.2.1 i (Finset.mem_sdiff.mp hi).2, zero_mul])
      linarith
    have hquad_d : (∑ i : Fin m, w i * d i) / (m : ℝ) = 2 * F_sh A lam_plus w := by
      have h1 : ∑ i : Fin m, w i * d i = quadForm W w / (m : ℝ) := by
        rw [quadForm_eq_sum_matVec, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => by dsimp [d, W]; ring)
      rw [h1]
      unfold F_sh; dsimp [W]
      field_simp
    rw [hsumT]
    have hexpand : ∑ i ∈ U, w i * (d i - μ) = (∑ i ∈ U, w i * d i) - μ * (∑ i ∈ U, w i) := by
      have : ∀ i ∈ U, w i * (d i - μ) = w i * d i - μ * w i := fun i _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexpand, hsum_all, hw_sumU, sub_div, hquad_d]
    have h2 : μ * (α * (m : ℝ)) / (m : ℝ) = α * μ := by field_simp
    linarith

/-- **Step 2.2.2 (Universal Concave Linear Descent — Eq. (2.2)).**
For ANY subset `S_peel ⊆ T = {i ∈ U : d_i > μ}` of saturated vertices, any `w' ∈ P(U \ S_peel, α)`
satisfies `F_sh(w) - F_sh(w') ≥ (1/m) ∑_{i ∈ S_peel} (d_i - μ)`. -/
lemma concave_peeling_descent (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (lam_plus : ℝ)
    (hspec : OneSidedSpectralBound A lam_plus) (hm : 0 < m)
    (U S_peel : Finset (Fin m)) (α μ : ℝ)
    (w : Fin m → ℝ) (hw : w ∈ boxPolytope U α)
    (hkkt_pos : ∀ i ∈ U, 0 < w i → μ ≤ matVec (shiftedMat A lam_plus) w i / (m : ℝ))
    (hkkt_sat : ∀ i ∈ U, μ < matVec (shiftedMat A lam_plus) w i / (m : ℝ) → w i = 1)
    (hSpeel_sub : S_peel ⊆ U.filter (fun i => μ < matVec (shiftedMat A lam_plus) w i / (m : ℝ)))
    (w' : Fin m → ℝ) (hw' : w' ∈ boxPolytope (U \ S_peel) α) :
    let d : Fin m → ℝ := fun i => matVec (shiftedMat A lam_plus) w i / (m : ℝ)
    F_sh A lam_plus w - F_sh A lam_plus w' ≥ (∑ i ∈ S_peel, (d i - μ)) / (m : ℝ) := by
  intro d
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hconc := F_sh_concavity A hAsymm lam_plus hspec hm w w' (by rw [hw'.2.2, hw.2.2])
  have hshift : (∑ i : Fin m, d i * (w' i - w i)) = ∑ i : Fin m, (d i - μ) * (w' i - w i) := by
    have h0 : ∑ i : Fin m, μ * (w' i - w i) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hw'.2.2, hw.2.2, sub_self, mul_zero]
    have hsplit : ∀ i : Fin m, (d i - μ) * (w' i - w i) = d i * (w' i - w i) - μ * (w' i - w i) :=
      fun i => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    linarith
  have hU_only : (∑ i : Fin m, (d i - μ) * (w' i - w i)) = ∑ i ∈ U, (d i - μ) * (w' i - w i) := by
    have hsplit : (∑ i : Fin m, (d i - μ) * (w' i - w i)) =
        (∑ i ∈ U, (d i - μ) * (w' i - w i)) + (∑ i ∈ Finset.univ \ U, (d i - μ) * (w' i - w i)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    have hzero : ∑ i ∈ Finset.univ \ U, (d i - μ) * (w' i - w i) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hiU : i ∉ U := (Finset.mem_sdiff.mp hi).2
      have hiUS : i ∉ U \ S_peel := fun h => hiU (Finset.mem_sdiff.mp h).1
      rw [hw.2.1 i hiU, hw'.2.1 i hiUS, sub_self, mul_zero]
    linarith
  have hSpeel_U : S_peel ⊆ U := Finset.Subset.trans hSpeel_sub (Finset.filter_subset _ U)
  have hsplitU : (∑ i ∈ U, (d i - μ) * (w' i - w i)) =
      (∑ i ∈ S_peel, (d i - μ) * (w' i - w i)) + (∑ i ∈ U \ S_peel, (d i - μ) * (w' i - w i)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSpeel_U]
  have hS_part : ∑ i ∈ S_peel, (d i - μ) * (w' i - w i) = -(∑ i ∈ S_peel, (d i - μ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hiF := Finset.mem_filter.mp (hSpeel_sub hi)
    have hwi1 : w i = 1 := hkkt_sat i hiF.1 hiF.2
    have hwi'0 : w' i = 0 := hw'.2.1 i (fun h => (Finset.mem_sdiff.mp h).2 hi)
    rw [hwi1, hwi'0]; ring
  have hrest_nonpos : ∑ i ∈ U \ S_peel, (d i - μ) * (w' i - w i) ≤ 0 := by
    refine Finset.sum_nonpos (fun i hi => ?_)
    have hiU : i ∈ U := (Finset.mem_sdiff.mp hi).1
    rcases lt_trichotomy (d i) μ with hlt | heq | hgt
    · -- d_i < μ → w_i = 0, w'_i ≥ 0
      have hwi0 : w i = 0 := by
        rcases (hw.1 i).1.eq_or_lt with h0 | hpos
        · exact h0.symm
        · exfalso; linarith [hkkt_pos i hiU hpos]
      rw [hwi0, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hw'.1 i).1
    · rw [heq, sub_self, zero_mul]
    · -- d_i > μ → w_i = 1, w'_i ≤ 1
      have hwi1 : w i = 1 := hkkt_sat i hiU hgt
      rw [hwi1]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [(hw'.1 i).2])
  have hsum_le : ∑ i : Fin m, d i * (w' i - w i) ≤ -(∑ i ∈ S_peel, (d i - μ)) := by
    linarith [hshift, hU_only, hsplitU, hS_part, hrest_nonpos]
  have hdiv := div_le_div_of_nonneg_right hsum_le hmpos.le
  rw [neg_div] at hdiv
  linarith

end PolytopeAndKKT

section NumericHelpers

/-- Elementary bracket `1.4142 < √2 < 1.4143`. -/
lemma sqrt_two_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Elementary Taylor bound `exp(-x) ≤ 1 - (3/4) x` for `x ∈ [0, 1/2]`. -/
lemma exp_neg_le_one_sub_three_quarters {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x) ≤ 1 - (3 / 4 : ℝ) * x := by
  have hexp_lb : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx0 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hprod : 1 ≤ (1 - (3 / 4 : ℝ) * x) * (1 + x + x ^ 2 / 2) := by
    have hdiff : (1 - (3 / 4 : ℝ) * x) * (1 + x + x ^ 2 / 2) - 1 =
        x * (2 - 2 * x - 3 * x ^ 2) / 8 := by ring
    have hpos : 0 ≤ 2 - 2 * x - 3 * x ^ 2 := by nlinarith
    have hmul : 0 ≤ x * (2 - 2 * x - 3 * x ^ 2) / 8 := by positivity
    linarith
  have h1 : 1 ≤ (1 - (3 / 4 : ℝ) * x) * Real.exp x := by
    have hcoeff : 0 ≤ 1 - (3 / 4 : ℝ) * x := by linarith
    nlinarith
  rw [Real.exp_neg]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [inv_eq_one_div, div_le_iff₀ hexp_pos]
  linarith

/-- Upper bound `τ = ε̃₀ + √(ε̃₀(1 + ε̃₀)) < 0.30 √ε'` for `ε' ∈ (0, 1/2]`, `0 ≤ ε̃₀ ≤ ε'/16`. -/
lemma tau_bound {ε' ε_tilde : ℝ} (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 2)
    (hεt0 : 0 ≤ ε_tilde) (hεt_le : ε_tilde ≤ ε' / 16) :
    ε_tilde + Real.sqrt (ε_tilde * (1 + ε_tilde)) < 0.30 * Real.sqrt ε' := by
  have hsq_pos : 0 < Real.sqrt ε' := Real.sqrt_pos.mpr hε'_pos
  have hsq_le : Real.sqrt ε' ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hε'_le
  have hsq_half : Real.sqrt (1 / 2 : ℝ) < 0.7072 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : ε_tilde ≤ (0.7072 / 16) * Real.sqrt ε' := by
    have hsq2 : Real.sqrt ε' * Real.sqrt ε' = ε' := Real.mul_self_sqrt hε'_pos.le
    nlinarith
  have h2 : Real.sqrt (ε_tilde * (1 + ε_tilde)) ≤ (1.016 / 4) * Real.sqrt ε' := by
    have hprod_le : ε_tilde * (1 + ε_tilde) ≤ (1.016 / 4) ^ 2 * ε' := by
      have h1e : 1 + ε_tilde ≤ 33 / 32 := by linarith
      nlinarith
    calc Real.sqrt (ε_tilde * (1 + ε_tilde))
        ≤ Real.sqrt ((1.016 / 4) ^ 2 * ε') := Real.sqrt_le_sqrt hprod_le
      _ = Real.sqrt ((1.016 / 4) ^ 2) * Real.sqrt ε' := Real.sqrt_mul (by positivity) _
      _ = (1.016 / 4) * Real.sqrt ε' := by rw [Real.sqrt_sq (by norm_num)]
  linarith

/-- Uniform closed-form floor (2.3) on `η ∈ [0, 2α]` where `α = (1/6)√ε'`, `ε' ≤ 1/2`. -/
lemma shifted_density_floor_2alpha {ε' ε_tilde κ η : ℝ}
    (_hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 2)
    (hεt0 : 0 ≤ ε_tilde) (hεt_le : ε_tilde ≤ ε' / 16)
    (hκ0 : 0 ≤ κ)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 2 * ((1 / 6) * Real.sqrt ε')) :
    0.728 - 1.31 * κ <
      1 - 2 * (η / (1 - η)) ^ 2 - ε_tilde * ((1 + η) / (1 - η)) ^ 2 - κ / (1 - η) := by
  have hsq2 := sqrt_two_bounds
  have hsq_le : Real.sqrt ε' ≤ 1 / Real.sqrt 2 := by
    calc Real.sqrt ε' ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hε'_le
      _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  set η_max : ℝ := 1 / (3 * Real.sqrt 2)
  have hη_max_lt : η_max < 0.23572 := by
    dsimp [η_max]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hsq2.1]
  have hη_le_max : η ≤ η_max := by
    have : 2 * ((1 / 6) * Real.sqrt ε') ≤ η_max := by
      dsimp [η_max]; field_simp at *; nlinarith [hsq_le]
    linarith
  have h1 : 1 - 2 * (0.23572 / (1 - 0.23572)) ^ 2 -
      (1 / 32 : ℝ) * ((1 + 0.23572) / (1 - 0.23572)) ^ 2 - κ / (1 - 0.23572) ≤
      1 - 2 * (η / (1 - η)) ^ 2 - ε_tilde * ((1 + η) / (1 - η)) ^ 2 - κ / (1 - η) := by
    have hmono := lemma2_1_closed_form_anti (ε_tilde := ε_tilde) (κ := κ)
      hεt0 hκ0 hη0 (le_trans hη_le_max hη_max_lt.le) (by norm_num)
    have hεt_32 : ε_tilde ≤ 1 / 32 := by linarith
    have hsq_nonneg : 0 ≤ ((1 + (0.23572 : ℝ)) / (1 - 0.23572)) ^ 2 := by positivity
    nlinarith
  have hnum : (0.728 : ℝ) - 1.31 * κ <
      1 - 2 * (0.23572 / (1 - 0.23572)) ^ 2 -
      (1 / 32 : ℝ) * ((1 + 0.23572) / (1 - 0.23572)) ^ 2 - κ / (1 - 0.23572) := by
    have hκ_le : κ / (1 - 0.23572) ≤ 1.31 * κ := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    have hconst : (0.728 : ℝ) <
        1 - 2 * (0.23572 / (1 - 0.23572)) ^ 2 -
        (1 / 32 : ℝ) * ((1 + 0.23572) / (1 - 0.23572)) ^ 2 := by norm_num
    linarith
  linarith

/-- Uniform closed-form floor (2.4) on `η ∈ [0, α]` where `α = (1/6)√ε'`, `ε' ≤ 1/2`. -/
lemma shifted_density_floor_alpha {ε' ε_tilde κ η : ℝ}
    (_hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 2)
    (hεt0 : 0 ≤ ε_tilde) (hεt_le : ε_tilde ≤ ε' / 16)
    (hκ0 : 0 ≤ κ)
    (hη0 : 0 ≤ η) (hη_le : η ≤ (1 / 6) * Real.sqrt ε') :
    0.914 - 1.14 * κ <
      1 - 2 * (η / (1 - η)) ^ 2 - ε_tilde * ((1 + η) / (1 - η)) ^ 2 - κ / (1 - η) := by
  have hsq2 := sqrt_two_bounds
  have hsq_le : Real.sqrt ε' ≤ 1 / Real.sqrt 2 := by
    calc Real.sqrt ε' ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hε'_le
      _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  set η_max : ℝ := 1 / (6 * Real.sqrt 2)
  have hη_max_lt : η_max < 0.11786 := by
    dsimp [η_max]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hsq2.1]
  have hη_le_max : η ≤ η_max := by
    have : (1 / 6) * Real.sqrt ε' ≤ η_max := by
      dsimp [η_max]; field_simp at *; nlinarith [hsq_le]
    linarith
  have h1 : 1 - 2 * (0.11786 / (1 - 0.11786)) ^ 2 -
      (1 / 32 : ℝ) * ((1 + 0.11786) / (1 - 0.11786)) ^ 2 - κ / (1 - 0.11786) ≤
      1 - 2 * (η / (1 - η)) ^ 2 - ε_tilde * ((1 + η) / (1 - η)) ^ 2 - κ / (1 - η) := by
    have hmono := lemma2_1_closed_form_anti (ε_tilde := ε_tilde) (κ := κ)
      hεt0 hκ0 hη0 (le_trans hη_le_max hη_max_lt.le) (by norm_num)
    have hεt_32 : ε_tilde ≤ 1 / 32 := by linarith
    have hsq_nonneg : 0 ≤ ((1 + (0.11786 : ℝ)) / (1 - 0.11786)) ^ 2 := by positivity
    nlinarith
  have hnum : (0.914 : ℝ) - 1.14 * κ <
      1 - 2 * (0.11786 / (1 - 0.11786)) ^ 2 -
      (1 / 32 : ℝ) * ((1 + 0.11786) / (1 - 0.11786)) ^ 2 - κ / (1 - 0.11786) := by
    have hκ_le : κ / (1 - 0.11786) ≤ 1.14 * κ := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    have hconst : (0.914 : ℝ) <
        1 - 2 * (0.11786 / (1 - 0.11786)) ^ 2 -
        (1 / 32 : ℝ) * ((1 + 0.11786) / (1 - 0.11786)) ^ 2 := by norm_num
    linarith
  linarith

/-- Helper: numeric contradiction between (2.7) and (2.8) when `α ≤ D' < 2α` and `κ ≤ ε'/10`. -/
lemma peeling_contradiction_numeric {ε' ε_tilde κ D' d_ratio : ℝ}
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 2)
    (hεt0 : 0 ≤ ε_tilde) (hεt_le : ε_tilde ≤ ε' / 16)
    (hκ0 : 0 ≤ κ) (hκ_le : κ ≤ ε' / 10)
    (hD'_ge : (1 / 6) * Real.sqrt ε' ≤ D') (hD'_lt : D' < 2 * ((1 / 6) * Real.sqrt ε'))
    (hub : d_ratio ≤ (1 + ε_tilde) * Real.exp (-ε' * D' / ((1 / 6) * Real.sqrt ε')))
    (hlb : 1 - (D' ^ 2 + 2 * D' * (ε_tilde + Real.sqrt (ε_tilde * (1 + ε_tilde)))) /
        (1 - D') ^ 2 - κ / (1 - D') ≤ d_ratio) :
    False := by
  set α : ℝ := (1 / 6) * Real.sqrt ε'
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hsq2 := sqrt_two_bounds
  have hα_lt : α < 0.11786 := by
    have hsq_le : Real.sqrt ε' ≤ 1 / Real.sqrt 2 := by
      calc Real.sqrt ε' ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hε'_le
        _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    dsimp [α]
    have h1 : (1 / 6 : ℝ) * (1 / Real.sqrt 2) < 0.11786 := by
      rw [show (1 / 6 : ℝ) * (1 / Real.sqrt 2) = 1 / (6 * Real.sqrt 2) by ring]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hsq2.1]
    nlinarith
  -- (2.7) Upper bound: d_ratio < 1 - 0.6875 ε'
  have hdsh_ub : d_ratio < 1 - 0.6875 * ε' := by
    have hexp_le : Real.exp (-ε' * D' / α) ≤ Real.exp (-ε') := by
      apply Real.exp_le_exp.mpr
      have h1 : 1 ≤ D' / α := (one_le_div hα_pos).mpr hD'_ge
      have : -ε' * D' / α = -ε' * (D' / α) := by ring
      rw [this]; nlinarith
    have hexp_tay := exp_neg_le_one_sub_three_quarters hε'_pos.le hε'_le
    have hchain : (1 + ε_tilde) * Real.exp (-ε' * D' / α) ≤
        (1 + ε' / 16) * (1 - (3 / 4 : ℝ) * ε') := by
      calc (1 + ε_tilde) * Real.exp (-ε' * D' / α)
          ≤ (1 + ε' / 16) * Real.exp (-ε') :=
            mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by linarith)
        _ ≤ (1 + ε' / 16) * (1 - (3 / 4 : ℝ) * ε') :=
            mul_le_mul_of_nonneg_left hexp_tay (by linarith)
    nlinarith [sq_pos_of_pos hε'_pos]
  -- (2.8) Lower bound: 1 - 0.54 ε' - 1.31 κ < d_ratio
  have hdsh_lb : 1 - 0.54 * ε' - 1.31 * κ < d_ratio := by
    set τ : ℝ := ε_tilde + Real.sqrt (ε_tilde * (1 + ε_tilde))
    have hτ_lt : τ < 0.30 * Real.sqrt ε' := tau_bound hε'_pos hε'_le hεt0 hεt_le
    have hD'_lt_num : D' < (1 / 3) * Real.sqrt ε' := by dsimp [α] at hD'_lt; linarith
    have hD'_lt_c : D' < 0.23572 := by linarith
    have h1D'_gt : 0.76428 < 1 - D' := by linarith
    have h1D'_sq : 0.5841 < (1 - D') ^ 2 := by nlinarith
    have hterm1 : (D' ^ 2 + 2 * D' * τ) / (1 - D') ^ 2 < 0.54 * ε' := by
      rw [div_lt_iff₀ (by positivity)]
      have hnum_lt : D' ^ 2 + 2 * D' * τ < ((1 / 9 : ℝ) + 2 * (1 / 3) * 0.30) * ε' := by
        have hD0 : 0 < D' := lt_of_lt_of_le hα_pos hD'_ge
        have hsq_id : Real.sqrt ε' ^ 2 = ε' := Real.sq_sqrt hε'_pos.le
        have hD2 : D' ^ 2 < (1 / 9 : ℝ) * ε' := by nlinarith
        have h2Dt : 2 * D' * τ < (2 * (1 / 3) * 0.30) * ε' := by
          have hτ0 : 0 ≤ τ := by dsimp [τ]; positivity
          nlinarith
        linarith
      nlinarith
    have hterm2 : κ / (1 - D') ≤ 1.31 * κ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  nlinarith

end NumericHelpers

section Theorem2_2

/-- Uniform vector `(α m / |U|) 1_U` lies in `boxPolytope U α`. -/
lemma uniformVec_mem_boxPolytope {m : ℕ} (U : Finset (Fin m)) (α : ℝ)
    (hα : 0 ≤ α) (hU_pos : 0 < U.card) (hU : α * (m : ℝ) ≤ (U.card : ℝ)) :
    (fun i : Fin m => if i ∈ U then α * (m : ℝ) / (U.card : ℝ) else 0) ∈ boxPolytope U α := by
  classical
  have hUpos_r : (0 : ℝ) < (U.card : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · exact ⟨div_nonneg (mul_nonneg hα (Nat.cast_nonneg _)) hUpos_r.le,
             (div_le_one hUpos_r).mpr hU⟩
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro i hi; simp [hi]
  · have hsum : ∑ i : Fin m, (if i ∈ U then α * (m : ℝ) / (U.card : ℝ) else 0) =
        ∑ _i ∈ U, (α * (m : ℝ) / (U.card : ℝ)) := by
      rw [← Finset.sum_filter (p := fun i => i ∈ U)]; simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    field_simp [hUpos_r.ne']

/-- Helper for Case A1 (halted step): weighted average + Lemma 2.1(3) give `μ_sh > 0.571 α ρ' m`. -/
lemma peeling_caseA_halted_floor {m : ℕ} (hm_pos : 0 < m)
    (A : Fin m → Fin m → ℝ) (lam_plus ε' α ρ' μ : ℝ)
    (hε'_le : ε' ≤ 1 / 2) (hα_pos : 0 < α) (hρ'_pos : 0 < ρ') (hμ_pos : 0 < μ)
    (U : Finset (Fin m)) (w : Fin m → ℝ) (hw : w ∈ boxPolytope U α)
    (hdU_lb : (0.914 - 1.14 * 0.05) * ρ' < shiftedDensity A lam_plus U)
    (hH_lb : (1 / 2) * α ^ 2 * shiftedDensity A lam_plus U ≤ F_sh A lam_plus w)
    (hall_ub : ∀ i ∈ U, 0 < w i → matVec (shiftedMat A lam_plus) w i / (m : ℝ) ≤ (1 + ε') * μ) :
    0.571 * α * ρ' * (m : ℝ) < (m : ℝ) * μ := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  let d : Fin m → ℝ := fun i => matVec (shiftedMat A lam_plus) w i / (m : ℝ)
  have hsum_wd : ∑ i : Fin m, w i * d i ≤ (1 + ε') * μ * (α * (m : ℝ)) := by
    have hle_i : ∀ i : Fin m, w i * d i ≤ w i * ((1 + ε') * μ) := by
      intro i
      by_cases hiU : i ∈ U
      · rcases (hw.1 i).1.eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (hall_ub i hiU hpos) hpos.le
      · rw [hw.2.1 i hiU]; simp
    calc ∑ i : Fin m, w i * d i
        ≤ ∑ i : Fin m, w i * ((1 + ε') * μ) := Finset.sum_le_sum (fun i _ => hle_i i)
      _ = (∑ i : Fin m, w i) * ((1 + ε') * μ) := (Finset.sum_mul _ _ _).symm
      _ = (1 + ε') * μ * (α * (m : ℝ)) := by rw [hw.2.2]; ring
  have hquad_d : (∑ i : Fin m, w i * d i) / (m : ℝ) = 2 * F_sh A lam_plus w := by
    have h1 : ∑ i : Fin m, w i * d i = quadForm (shiftedMat A lam_plus) w / (m : ℝ) := by
      rw [quadForm_eq_sum_matVec, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by dsimp [d]; ring)
    rw [h1]; unfold F_sh; field_simp
  have h2H_le : 2 * F_sh A lam_plus w ≤ (1 + ε') * μ * α := by
    have hdiv := div_le_div_of_nonneg_right hsum_wd hm_r.le
    rw [hquad_d] at hdiv
    have hrhs : (1 + ε') * μ * (α * (m : ℝ)) / (m : ℝ) = (1 + ε') * μ * α := by field_simp
    linarith
  have hαd_le : α * shiftedDensity A lam_plus U ≤ (1 + ε') * μ := by
    have h1 : α ^ 2 * shiftedDensity A lam_plus U ≤ 2 * F_sh A lam_plus w := by linarith
    have h2 : α * (α * shiftedDensity A lam_plus U) ≤ α * ((1 + ε') * μ) := by linarith
    exact le_of_mul_le_mul_left h2 hα_pos
  have h15 : (1 + ε') ≤ 1.5 := by linarith
  have h1 : (0.571 : ℝ) * 1.5 < 0.914 - 1.14 * 0.05 := by norm_num
  have hpos : 0 < α * ρ' := mul_pos hα_pos hρ'_pos
  have ha := mul_lt_mul_of_pos_left hdU_lb hα_pos
  have hb := mul_lt_mul_of_pos_right h1 hpos
  have h3 : (1 + ε') * μ ≤ 1.5 * μ := mul_le_mul_of_nonneg_right h15 hμ_pos.le
  have hμ_lb : 0.571 * α * ρ' < μ := by linarith
  have := mul_lt_mul_of_pos_right hμ_lb hm_r
  linarith

/-- Helper for Case A2 (peeling step): one-step exponential decay (2.6). -/
lemma peeling_caseA_step_decay {m : ℕ} (hm_pos : 0 < m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (lam_plus : ℝ)
    (hspec : OneSidedSpectralBound A lam_plus)
    {ε' ε_tilde α ρ' μ D t : ℝ} (hε'_pos : 0 < ε') (hα_pos : 0 < α) (ht_pos : 0 < t)
    (U Tplus : Finset (Fin m)) (w : Fin m → ℝ) (hw : w ∈ boxPolytope U α)
    (hH_pos : 0 < F_sh A lam_plus w)
    (hH_ub : F_sh A lam_plus w ≤ (1 / 2) * α ^ 2 * (1 + ε_tilde) * ρ' * Real.exp (-ε' * D / α))
    (hcaseA : (1 / 2) * (2 * F_sh A lam_plus w / α) ≤ μ)
    (hkkt_pos : ∀ i ∈ U, 0 < w i → μ ≤ matVec (shiftedMat A lam_plus) w i / (m : ℝ))
    (hkkt_sat : ∀ i ∈ U, μ < matVec (shiftedMat A lam_plus) w i / (m : ℝ) → w i = 1)
    (hTp_sub_T : Tplus ⊆ U.filter (fun i => μ < matVec (shiftedMat A lam_plus) w i / (m : ℝ)))
    (hTp_gt : ∀ i ∈ Tplus, (1 + ε') * μ < matVec (shiftedMat A lam_plus) w i / (m : ℝ))
    (ht_def : t = (Tplus.card : ℝ) / (m : ℝ)) :
    ∀ w' ∈ boxPolytope (U \ Tplus) α,
      F_sh A lam_plus w' ≤
        (1 / 2) * α ^ 2 * (1 + ε_tilde) * ρ' * Real.exp (-ε' * (D + t) / α) := by
  intro w' hw'
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  let d : Fin m → ℝ := fun i => matVec (shiftedMat A lam_plus) w i / (m : ℝ)
  have hdesc := concave_peeling_descent A hAsymm lam_plus hspec hm_pos U Tplus α μ w hw
    hkkt_pos hkkt_sat hTp_sub_T w' hw'
  have hsum_lb : ε' * μ * (Tplus.card : ℝ) ≤ ∑ i ∈ Tplus, (d i - μ) := by
    calc ε' * μ * (Tplus.card : ℝ) = ∑ _i ∈ Tplus, (ε' * μ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ Tplus, (d i - μ) :=
          Finset.sum_le_sum (fun i hi => by linarith [hTp_gt i hi])
  have h1 : ε' * μ * t ≤ (∑ i ∈ Tplus, (d i - μ)) / (m : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hsum_lb hm_r.le
    have hlhs : ε' * μ * (Tplus.card : ℝ) / (m : ℝ) = ε' * μ * t := by rw [ht_def]; ring
    linarith
  have h2 : (ε' * t / α) * F_sh A lam_plus w = ε' * ((1 / 2) * (2 * F_sh A lam_plus w / α)) * t := by
    field_simp [hα_pos.ne']
  have h3 : ε' * ((1 / 2) * (2 * F_sh A lam_plus w / α)) * t ≤ ε' * μ * t := by
    have hpos : 0 ≤ ε' * t := mul_nonneg hε'_pos.le ht_pos.le
    have := mul_le_mul_of_nonneg_right hcaseA hpos
    linarith
  have hstep : F_sh A lam_plus w' ≤ (1 - ε' * t / α) * F_sh A lam_plus w := by linarith
  have hexp_step : (1 - ε' * t / α) ≤ Real.exp (-ε' * t / α) := by
    have h := Real.add_one_le_exp (-ε' * t / α)
    have heq : -ε' * t / α + 1 = 1 - ε' * t / α := by ring
    linarith
  have hexp_mul : Real.exp (-ε' * t / α) * Real.exp (-ε' * D / α) =
      Real.exp (-ε' * (D + t) / α) := by
    rw [← Real.exp_add]; congr 1; ring
  calc F_sh A lam_plus w'
      ≤ (1 - ε' * t / α) * F_sh A lam_plus w := hstep
    _ ≤ Real.exp (-ε' * t / α) * F_sh A lam_plus w :=
        mul_le_mul_of_nonneg_right hexp_step hH_pos.le
    _ ≤ Real.exp (-ε' * t / α) *
        ((1 / 2) * α ^ 2 * (1 + ε_tilde) * ρ' * Real.exp (-ε' * D / α)) :=
        mul_le_mul_of_nonneg_left hH_ub (Real.exp_pos _).le
    _ = (1 / 2) * α ^ 2 * (1 + ε_tilde) * ρ' *
        (Real.exp (-ε' * t / α) * Real.exp (-ε' * D / α)) := by ring
    _ = (1 / 2) * α ^ 2 * (1 + ε_tilde) * ρ' * Real.exp (-ε' * (D + t) / α) := by rw [hexp_mul]

/-- **Theorem 2.2(1) (Perturbed Shifted Corollary B1c-SI — Peeling Halting & Shifted Regularity).**
For `ε' ∈ (0, 1/2]`, `α = (1/6)√ε'`, `0 ≤ ε̃₀ ≤ ε'/16`, `κ = λ_+ / (m ρ') ≤ ε'/10`, and
`HasFractionalCap A α ((1 + ε̃₀) ρ')`, saturated-peeling Box-QP on `W_sh` halts with peeled
mass `D < α`, returning `w ∈ [0,1]^m` of total mass `α m` and `μ_sh > 0.571 α ρ' m` such that
every `i` with `w i > 0` satisfies `μ_sh ≤ (W_sh w)_i ≤ (1 + ε') μ_sh`. -/
theorem theorem2_2_peeling_halting {m : ℕ} (hm : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (hAnonneg : ∀ i j, 0 ≤ A i j)
    (lam_plus ε' ε_tilde : ℝ)
    (hlam : 0 ≤ lam_plus) (hspec : OneSidedSpectralBound A lam_plus)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 2)
    (hεt0 : 0 ≤ ε_tilde) (hεt_le : ε_tilde ≤ ε' / 16)
    (ρ' : ℝ) (hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, A i j) / ((m : ℝ) ^ 2))
    (hρ'_pos : 0 < ρ')
    (hcap : HasFractionalCap A ((1 / 6) * Real.sqrt ε') ((1 + ε_tilde) * ρ'))
    (hκ_le : lam_plus / ((m : ℝ) * ρ') ≤ ε' / 10) :
    let α : ℝ := (1 / 6) * Real.sqrt ε'
    ∃ (w : Fin m → ℝ) (μ_sh : ℝ),
      (∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i : Fin m, w i = α * (m : ℝ)) ∧
      (0.571 * α * ρ' * (m : ℝ) < μ_sh) ∧
      (∀ i : Fin m, 0 < w i →
        μ_sh ≤ matVec (shiftedMat A lam_plus) w i ∧
        matVec (shiftedMat A lam_plus) w i ≤ (1 + ε') * μ_sh) := by
  classical
  intro α
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  set κ : ℝ := lam_plus / ((m : ℝ) * ρ')
  have hκ0 : 0 ≤ κ := div_nonneg hlam (mul_pos hm_r hρ'_pos).le
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hsq2 := sqrt_two_bounds
  have hα_lt : α < 0.11786 := by
    have hsq_le : Real.sqrt ε' ≤ 1 / Real.sqrt 2 := by
      calc Real.sqrt ε' ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hε'_le
        _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    dsimp [α]
    have h1 : (1 / 6 : ℝ) * (1 / Real.sqrt 2) < 0.11786 := by
      rw [show (1 / 6 : ℝ) * (1 / Real.sqrt 2) = 1 / (6 * Real.sqrt 2) by ring]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hsq2.1]
    nlinarith
  -- Helper: any subset S with η = 1 - |S|/m ≤ 2α satisfies |S|/m > α and d_sh(S) > 0.66 ρ'
  have hfloor_2α : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ 2 * α →
      0 < S.card ∧ α * (m : ℝ) < (S.card : ℝ) ∧ 0.66 * ρ' < shiftedDensity A lam_plus S := by
    intro S hη_le
    set η : ℝ := 1 - (S.card : ℝ) / (m : ℝ)
    have hη_lt : η < 0.23572 := by linarith
    have hS_gt_α : α * (m : ℝ) < (S.card : ℝ) := by
      have hdiv : α < (S.card : ℝ) / (m : ℝ) := by dsimp [η] at hη_lt; linarith
      exact (lt_div_iff₀ hm_r).mp hdiv
    have hS_pos : 0 < S.card := by
      have : (0 : ℝ) < (S.card : ℝ) := lt_trans (mul_pos hα_pos hm_r) hS_gt_α
      exact_mod_cast this
    have hη0 : 0 ≤ η := by
      have hle : (S.card : ℝ) ≤ (m : ℝ) := by
        have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
      dsimp [η]
      have : (S.card : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_r).mpr hle
      linarith
    have hbw2 := lemma2_1_unconditional_closed_form hm_pos A hAsymm hAnonneg
      lam_plus α ε_tilde hlam hεt0 (by linarith) ρ' hρ'_def hρ'_pos hcap S hS_pos (by linarith)
    have hfl := shifted_density_floor_2alpha hε'_pos hε'_le hεt0 hεt_le hκ0 hη0 hη_le
    have hκ05 : κ ≤ 0.05 := by linarith
    have h66 : (0.66 : ℝ) < shiftedDensity A lam_plus S / ρ' := by linarith
    exact ⟨hS_pos, hS_gt_α, (lt_div_iff₀ hρ'_pos).mp h66⟩
  -- Strong induction on k = |U|
  have hind : ∀ k : ℕ, ∀ U : Finset (Fin m), U.card = k →
      let D : ℝ := 1 - (U.card : ℝ) / (m : ℝ)
      D < α →
      (∀ w ∈ boxPolytope U α,
        F_sh A lam_plus w ≤ (1 / 2) * α ^ 2 * (1 + ε_tilde) * ρ' * Real.exp (-ε' * D / α)) →
      ∃ (w : Fin m → ℝ) (μ_sh : ℝ),
        (∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) ∧
        (∑ i : Fin m, w i = α * (m : ℝ)) ∧
        (0.571 * α * ρ' * (m : ℝ) < μ_sh) ∧
        (∀ i : Fin m, 0 < w i →
          μ_sh ≤ matVec (shiftedMat A lam_plus) w i ∧
          matVec (shiftedMat A lam_plus) w i ≤ (1 + ε') * μ_sh) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U hcard D hD_lt hH_ub
      have hU_info := hfloor_2α U (by dsimp [D] at hD_lt; linarith)
      rcases hU_info with ⟨hU_pos, hU_gt_α, hdU_66⟩
      -- Obtain global maximizer w on P(U, α)
      rcases exists_maximizer_F_sh A lam_plus U α hα_pos.le hU_pos hU_gt_α.le with ⟨w, hw, hmax⟩
      set H : ℝ := F_sh A lam_plus w
      -- Uniform test vector lower bound on H
      have hvU_mem := uniformVec_mem_boxPolytope U α hα_pos.le hU_pos hU_gt_α.le
      have hH_lb_dsh : (1 / 2) * α ^ 2 * shiftedDensity A lam_plus U ≤ H := by
        rw [← F_sh_uniform_eq A lam_plus α U hm_pos hU_pos]
        exact hmax hvU_mem
      have hH_pos : 0 < H := by
        have : 0 < (1 / 2) * α ^ 2 * (0.66 * ρ') := by positivity
        nlinarith
      -- Apply first-principles KKT on P(U, α)
      rcases kkt_optimality A hAsymm lam_plus hm_pos U α hα_pos hU_gt_α w hw hmax with
        ⟨μ, hkkt_pos, _, hkkt_sat, hT_card, hT_excess⟩
      let d : Fin m → ℝ := fun i => matVec (shiftedMat A lam_plus) w i / (m : ℝ)
      let T : Finset (Fin m) := U.filter (fun i => μ < d i)
      set dbar : ℝ := 2 * H / α
      have hdbar_pos : 0 < dbar := div_pos (by linarith) hα_pos
      -- Eliminate Case B: μ < (1/2) * dbar leads to H' < 0 contradicting Lemma 2.1(3)
      have hcaseA : (1 / 2) * dbar ≤ μ := by
        by_contra hB
        push Not at hB
        have hT_sum_gt : H < (∑ i ∈ T, (d i - μ)) / (m : ℝ) := by
          have h1 : α * μ < α * ((1 / 2) * dbar) := mul_lt_mul_of_pos_left hB hα_pos
          have h2 : α * ((1 / 2) * dbar) = H := by dsimp [dbar]; field_simp
          linarith [hT_excess]
        have hT_sub_U : T ⊆ U := Finset.filter_subset _ U
        let U' : Finset (Fin m) := U \ T
        have hD'_le : 1 - (U'.card : ℝ) / (m : ℝ) ≤ 2 * α := by
          have hcard' : (U'.card : ℝ) = (U.card : ℝ) - (T.card : ℝ) := by
            rw [Finset.card_sdiff_of_subset hT_sub_U, Nat.cast_sub (Finset.card_le_card hT_sub_U)]
          have hT_div : (T.card : ℝ) / (m : ℝ) ≤ α := (div_le_iff₀ hm_r).mpr hT_card
          rw [hcard', sub_div]; dsimp [D] at hD_lt; linarith
        rcases hfloor_2α U' hD'_le with ⟨hU'_pos, hU'_gt_α, hdU'_66⟩
        rcases exists_maximizer_F_sh A lam_plus U' α hα_pos.le hU'_pos hU'_gt_α.le with
          ⟨w', hw', hmax'⟩
        have hdesc := concave_peeling_descent A hAsymm lam_plus hspec hm_pos U T α μ w hw
          hkkt_pos hkkt_sat (Finset.Subset.refl T) w' hw'
        have hH'_neg : F_sh A lam_plus w' < 0 := by linarith
        have hvU'_mem := uniformVec_mem_boxPolytope U' α hα_pos.le hU'_pos hU'_gt_α.le
        have h1 : F_sh A lam_plus (fun i => if i ∈ U' then α * (m : ℝ) / (U'.card : ℝ) else 0) ≤
            F_sh A lam_plus w' := hmax' hvU'_mem
        rw [F_sh_uniform_eq A lam_plus α U' hm_pos hU'_pos] at h1
        have h2 : 0 < (1 / 2) * α ^ 2 * (0.66 * ρ') := by positivity
        nlinarith
      -- Now in Case A: μ ≥ (1/2) dbar > 0
      have hμ_pos : 0 < μ := by linarith
      let Tplus : Finset (Fin m) := U.filter (fun i => (1 + ε') * μ < d i)
      by_cases hhalt : Tplus = ∅
      · -- Subcase A1: Tplus = ∅ → HALT!
        have hall_ub : ∀ i ∈ U, 0 < w i → d i ≤ (1 + ε') * μ := by
          intro i hiU _
          by_contra hgt; push Not at hgt
          have : i ∈ Tplus := Finset.mem_filter.mpr ⟨hiU, hgt⟩
          rw [hhalt] at this; exact Finset.notMem_empty i this
        refine ⟨w, (m : ℝ) * μ, hw.1, hw.2.2, ?_, ?_⟩
        · have hD0 : 0 ≤ D := by
            have hle : (U.card : ℝ) ≤ (m : ℝ) := by
              have := Finset.card_le_univ U; rw [Fintype.card_fin] at this; exact_mod_cast this
            dsimp [D]; have : (U.card : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_r).mpr hle; linarith
          have hbw2_α := lemma2_1_unconditional_closed_form hm_pos A hAsymm hAnonneg
            lam_plus α ε_tilde hlam hεt0 (by linarith) ρ' hρ'_def hρ'_pos hcap U hU_pos (by linarith)
          have hfl_α := shifted_density_floor_alpha hε'_pos hε'_le hεt0 hεt_le hκ0 hD0 hD_lt.le
          have hdU_lb : (0.914 - 1.14 * 0.05) * ρ' < shiftedDensity A lam_plus U := by
            have hκ05 : κ ≤ 0.05 := by linarith
            have : 0.914 - 1.14 * 0.05 < shiftedDensity A lam_plus U / ρ' := by linarith
            exact (lt_div_iff₀ hρ'_pos).mp this
          exact peeling_caseA_halted_floor hm_pos A lam_plus ε' α ρ' μ hε'_le hα_pos hρ'_pos hμ_pos
            U w hw hdU_lb hH_lb_dsh hall_ub
        · intro i hwi
          have hiU : i ∈ U := by
            by_contra hnot; linarith [hw.2.1 i hnot]
          have hge : μ ≤ d i := hkkt_pos i hiU hwi
          have hle : d i ≤ (1 + ε') * μ := hall_ub i hiU hwi
          have hdi_eq : matVec (shiftedMat A lam_plus) w i = (m : ℝ) * d i := by
            dsimp [d]; field_simp
          rw [hdi_eq]
          refine ⟨mul_le_mul_of_nonneg_left hge hm_r.le, ?_⟩
          have : (1 + ε') * ((m : ℝ) * μ) = (m : ℝ) * ((1 + ε') * μ) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hle hm_r.le
      · -- Subcase A2: Tplus ≠ ∅ → peel Tplus and apply exponential decay
        have hTp_ne : Tplus.Nonempty := Finset.nonempty_iff_ne_empty.mpr hhalt
        have hTp_sub_T : Tplus ⊆ T := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiU, hgt⟩
          refine Finset.mem_filter.mpr ⟨hiU, ?_⟩
          have hmul_pos : 0 < ε' * μ := mul_pos hε'_pos hμ_pos
          linarith
        have hTp_sub_U : Tplus ⊆ U := Finset.Subset.trans hTp_sub_T (Finset.filter_subset _ U)
        let U' : Finset (Fin m) := U \ Tplus
        set t : ℝ := (Tplus.card : ℝ) / (m : ℝ)
        have ht_pos : 0 < t := div_pos (by exact_mod_cast hTp_ne.card_pos) hm_r
        have ht_le_α : t ≤ α := by
          have hle : (Tplus.card : ℝ) ≤ (T.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hTp_sub_T
          exact (div_le_iff₀ hm_r).mpr (le_trans hle hT_card)
        set D' : ℝ := 1 - (U'.card : ℝ) / (m : ℝ)
        have hD'_eq : D' = D + t := by
          have hcard' : (U'.card : ℝ) = (U.card : ℝ) - (Tplus.card : ℝ) := by
            rw [Finset.card_sdiff_of_subset hTp_sub_U, Nat.cast_sub (Finset.card_le_card hTp_sub_U)]
          dsimp [D', D, t]; rw [hcard', sub_div]; ring
        have hD'_lt_2α : D' < 2 * α := by linarith
        have hH'_ub : ∀ w' ∈ boxPolytope U' α,
            F_sh A lam_plus w' ≤
              (1 / 2) * α ^ 2 * (1 + ε_tilde) * ρ' * Real.exp (-ε' * D' / α) := by
          rw [hD'_eq]
          exact peeling_caseA_step_decay hm_pos A hAsymm lam_plus hspec hε'_pos hα_pos ht_pos
            U Tplus w hw hH_pos (hH_ub w hw) hcaseA hkkt_pos hkkt_sat hTp_sub_T
            (fun i hi => (Finset.mem_filter.mp hi).2) rfl
        by_cases hD'_lt : D' < α
        · have hcard_lt : U'.card < k := by
            have h : U'.card = U.card - Tplus.card := Finset.card_sdiff_of_subset hTp_sub_U
            have hTp_pos : 0 < Tplus.card := hTp_ne.card_pos
            have hle : Tplus.card ≤ U.card := Finset.card_le_card hTp_sub_U
            omega
          exact ih U'.card hcard_lt U' rfl hD'_lt hH'_ub
        · exfalso
          push Not at hD'_lt
          rcases hfloor_2α U' hD'_lt_2α.le with ⟨hU'_pos, hU'_gt_α, _⟩
          have hU'_lt_m : U'.card < m := by
            have h1 : (U'.card : ℝ) < (m : ℝ) := by
              have : (U'.card : ℝ) / (m : ℝ) = 1 - D' := by dsimp [D']; ring
              have : (U'.card : ℝ) / (m : ℝ) < 1 := by linarith
              exact (div_lt_one hm_r).mp this
            exact_mod_cast h1
          have hvU'_mem := uniformVec_mem_boxPolytope U' α hα_pos.le hU'_pos hU'_gt_α.le
          have hUb_v := hH'_ub _ hvU'_mem
          rw [F_sh_uniform_eq A lam_plus α U' hm_pos hU'_pos] at hUb_v
          have hd_ub : shiftedDensity A lam_plus U' / ρ' ≤
              (1 + ε_tilde) * Real.exp (-ε' * D' / α) := by
            rw [div_le_iff₀ hρ'_pos]
            have hfac_pos : 0 < (1 / 2) * α ^ 2 := by positivity
            have h1 : ((1 / 2) * α ^ 2) * shiftedDensity A lam_plus U' ≤
                ((1 / 2) * α ^ 2) * ((1 + ε_tilde) * Real.exp (-ε' * D' / α) * ρ') := by
              linarith
            exact le_of_mul_le_mul_left h1 hfac_pos
          have hsharp := lemma2_1_exact_sharp hm_pos A hAsymm hAnonneg
            lam_plus α ε_tilde hlam hεt0 ρ' hρ'_def hρ'_pos hcap U' hU'_pos hU'_lt_m hD'_lt
          exact peeling_contradiction_numeric hε'_pos hε'_le hεt0 hεt_le hκ0 hκ_le
            hD'_lt hD'_lt_2α hd_ub hsharp
  -- Apply strong induction to U_0 = Finset.univ (D_0 = 0)
  refine hind m Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]) ?_ ?_
  · rw [Finset.card_univ, Fintype.card_fin, div_self hm_r.ne', sub_self]
    exact hα_pos
  · intro w hw
    have hD0 : (1 : ℝ) - ((Finset.univ : Finset (Fin m)).card : ℝ) / (m : ℝ) = 0 := by
      rw [Finset.card_univ, Fintype.card_fin, div_self hm_r.ne', sub_self]
    rw [hD0]
    simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
    have hcap_w := hcap w hw.1 (by rw [hw.2.2])
    rw [hw.2.2] at hcap_w
    unfold F_sh
    rw [quadForm_shiftedMat]
    have hsq_nonneg : 0 ≤ lam_plus * ∑ i : Fin m, (w i) ^ 2 :=
      mul_nonneg hlam (Finset.sum_nonneg (fun i _ => sq_nonneg (w i)))
    have hnum : quadForm A w - lam_plus * ∑ i : Fin m, (w i) ^ 2 ≤
        (1 + ε_tilde) * ρ' * (α * (m : ℝ)) ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    have hrhs : (1 + ε_tilde) * ρ' * (α * (m : ℝ)) ^ 2 / (2 * (m : ℝ) ^ 2) =
        (1 / 2) * α ^ 2 * (1 + ε_tilde) * ρ' := by field_simp
    linarith

/-- **Theorem 2.2(2) (Shift Removal — True Graph Regularity).**
Under `κ = λ_+ / (m ρ') ≤ (1/120) (ε')^(3/2)` (which automatically implies `κ ≤ ε'/10`),
adding back `+λ_+ w_i` yields `w ∈ [0,1]^m` of total mass `α m` and `d_min = μ_sh` satisfying:
- `0.571 α ρ' m < d_min` (hence `(1/2) α ρ' m < d_min`),
- `d_min ≤ α m` (when `A_{ij} ≤ 1`),
- `d_min ≤ (A w)_i ≤ (1 + (11/10) ε') d_min` for every `i` with `w_i > 0`. -/
theorem theorem2_2_shift_removal {m : ℕ} (hm : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A)
    (hAnonneg : ∀ i j, 0 ≤ A i j) (hAle1 : ∀ i j, A i j ≤ 1)
    (lam_plus ε' ε_tilde : ℝ)
    (hlam : 0 ≤ lam_plus) (hspec : OneSidedSpectralBound A lam_plus)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 2)
    (hεt0 : 0 ≤ ε_tilde) (hεt_le : ε_tilde ≤ ε' / 16)
    (ρ' : ℝ) (hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, A i j) / ((m : ℝ) ^ 2))
    (hρ'_pos : 0 < ρ')
    (hcap : HasFractionalCap A ((1 / 6) * Real.sqrt ε') ((1 + ε_tilde) * ρ'))
    (hκ_shift : lam_plus / ((m : ℝ) * ρ') ≤ (1 / 120) * (ε' * Real.sqrt ε')) :
    let α : ℝ := (1 / 6) * Real.sqrt ε'
    ∃ (w : Fin m → ℝ) (d_min : ℝ),
      (∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i : Fin m, w i = α * (m : ℝ)) ∧
      (0.571 * α * ρ' * (m : ℝ) < d_min) ∧
      ((1 / 2) * α * ρ' * (m : ℝ) < d_min) ∧
      (d_min ≤ α * (m : ℝ)) ∧
      (∀ i : Fin m, 0 < w i →
        d_min ≤ matVec A w i ∧ matVec A w i ≤ (1 + (11 / 10 : ℝ) * ε') * d_min) := by
  intro α
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hκ_le : lam_plus / ((m : ℝ) * ρ') ≤ ε' / 10 := by
    have hsq_le : Real.sqrt ε' ≤ 1 := by
      calc Real.sqrt ε' ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    nlinarith
  rcases theorem2_2_peeling_halting hm A hAsymm hAnonneg lam_plus ε' ε_tilde hlam hspec
    hε'_pos hε'_le hεt0 hεt_le ρ' hρ'_def hρ'_pos hcap hκ_le with
    ⟨w, d_min, hw_box, hw_sum, hd_571, hreg_sh⟩
  have hw_sum_α : ∑ i : Fin m, w i = α * (m : ℝ) := hw_sum
  have hd_571_α : 0.571 * α * ρ' * (m : ℝ) < d_min := hd_571
  have hd_half : (1 / 2) * α * ρ' * (m : ℝ) < d_min := by
    have : 0 < α * ρ' * (m : ℝ) := by positivity
    linarith
  have hd_pos : 0 < d_min := lt_trans (by positivity) hd_half
  -- Show d_min ≤ α m by picking any i with w_i > 0
  have hd_le_αm : d_min ≤ α * (m : ℝ) := by
    have hex : ∃ i : Fin m, 0 < w i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin m, w i = 0 :=
        Finset.sum_eq_zero (fun i _ => le_antisymm (hall i) (hw_box i).1)
      linarith [mul_pos hα_pos hm_r, hw_sum_α]
    rcases hex with ⟨i, hwi⟩
    have hge := (hreg_sh i hwi).1
    rw [matVec_shiftedMat] at hge
    have hAw_le : matVec A w i ≤ α * (m : ℝ) := by
      unfold matVec
      calc ∑ j : Fin m, A i j * w j
          ≤ ∑ j : Fin m, 1 * w j :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hAle1 i j) (hw_box j).1)
        _ = α * (m : ℝ) := by simp [hw_sum_α]
    have hlamw : 0 ≤ lam_plus * w i := mul_nonneg hlam (hw_box i).1
    linarith
  -- Shift removal: lam_plus / d_min ≤ (1/10) ε'
  have hlam_ratio : lam_plus ≤ ((1 / 10 : ℝ) * ε') * d_min := by
    have hlam_ub : lam_plus ≤ (1 / 120) * (ε' * Real.sqrt ε') * ((m : ℝ) * ρ') :=
      (div_le_iff₀ (mul_pos hm_r hρ'_pos)).mp hκ_shift
    have h12 : (1 / 12 : ℝ) * Real.sqrt ε' * ((m : ℝ) * ρ') < d_min := by
      dsimp [α] at hd_half; linarith
    have hmul : (1 / 10 : ℝ) * ε' * ((1 / 12 : ℝ) * Real.sqrt ε' * ((m : ℝ) * ρ')) =
        (1 / 120) * (ε' * Real.sqrt ε') * ((m : ℝ) * ρ') := by ring
    nlinarith
  refine ⟨w, d_min, hw_box, hw_sum, hd_571, hd_half, hd_le_αm, ?_⟩
  intro i hwi
  rcases hreg_sh i hwi with ⟨hlo, hhi⟩
  rw [matVec_shiftedMat] at hlo hhi
  have hlamw_nonneg : 0 ≤ lam_plus * w i := mul_nonneg hlam (hw_box i).1
  have hlamw_le : lam_plus * w i ≤ lam_plus := by
    calc lam_plus * w i ≤ lam_plus * 1 := mul_le_mul_of_nonneg_left (hw_box i).2 hlam
      _ = lam_plus := mul_one _
  constructor
  · linarith
  · linarith

end Theorem2_2

end SpectralAKS
