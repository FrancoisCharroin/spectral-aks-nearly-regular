import SpectralAKS.Defs

/-!
# Step 1: Hereditary `1⊥`-Subspace Interlacing & Non-Regular `λ₂` Counterexample

Formalizes:
- **Lemma 1.1 (`lemma1_1_hereditary_interlacing`, `lemma1_1_hereditary_interlacing_lower`,
  `lemma1_1_graph_interlacing`):** Exact zero-extension proof that `λ_max^⊥(A_U) ≤ λ_max^⊥(A)`
  (and `λ_max(P_U A_U P_U) ≤ λ_max(P_n A P_n)`) hereditarily on every induced subset `U`.
- **Proposition 1.2 (`prop1_2_regular_quad_bound`, `prop1_2_disconnected_counterexample`,
  `prop1_2_disconnected_exact_max`):** Regular graph spectral bound and the explicit non-regular
  separation witness `K_r ⊔ K̄_r` (`n = 2r`, `r ≥ 2`) showing `λ_2(A) ≤ 0` while
  `λ_max^⊥(A) = (n - 2)/4`.
-/

open Finset BigOperators

namespace SpectralAKS

section Lemma1_1

/-- **Lemma 1.1 (Hereditary `1⊥`-Subspace Interlacing — Subset Form).**
If `xᵀ A x ≤ Λ ‖x‖₂²` for all `x ∈ 1_n^⊥`, then for every subset `U ⊆ Fin n` and every
`v : U → ℝ` with `∑ u ∈ U, v u = 0`, we have `∑ u,w ∈ U, v_u A_{uw} v_w ≤ Λ ∑ u ∈ U, v_u²`. -/
theorem lemma1_1_hereditary_interlacing {n : ℕ} (A : Fin n → Fin n → ℝ) (Λ : ℝ)
    (hA : OneSidedSpectralBound A Λ) (U : Finset (Fin n)) (v : Fin n → ℝ)
    (hv_orth : ∑ u ∈ U, v u = 0) :
    (∑ u ∈ U, ∑ w ∈ U, v u * A u w * v w) ≤ Λ * ∑ u ∈ U, (v u) ^ 2 := by
  classical
  let x : Fin n → ℝ := fun i => if i ∈ U then v i else 0
  have hx_orth : ∑ i : Fin n, x i = 0 := by
    have hsum : ∑ i : Fin n, x i = ∑ i ∈ U, v i := by
      rw [← Finset.sum_filter (p := fun i => i ∈ U)]
      simp
    rw [hsum, hv_orth]
  have hx_norm : ∑ i : Fin n, (x i) ^ 2 = ∑ u ∈ U, (v u) ^ 2 := by
    have hsq : ∀ i : Fin n, (x i) ^ 2 = if i ∈ U then (v i) ^ 2 else 0 := by
      intro i; dsimp [x]; split_ifs <;> ring
    simp_rw [hsq]
    rw [← Finset.sum_filter (p := fun i => i ∈ U)]
    simp
  have hx_quad : quadForm A x = ∑ u ∈ U, ∑ w ∈ U, v u * A u w * v w := by
    unfold quadForm
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, x i * A i j * x j) =
          if i ∈ U then ∑ w ∈ U, v i * A i w * v w else 0 := by
      intro i
      by_cases hi : i ∈ U
      · simp only [hi, ↓reduceIte]
        have hterm : ∀ j : Fin n, x i * A i j * x j = if j ∈ U then v i * A i j * v j else 0 := by
          intro j
          dsimp [x]
          by_cases hj : j ∈ U <;> simp [hi, hj]
        simp_rw [hterm]
        rw [← Finset.sum_filter (p := fun j => j ∈ U)]
        simp
      · simp only [hi, ↓reduceIte, x, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner]
    rw [← Finset.sum_filter (p := fun i => i ∈ U)]
    simp
  have hbound := hA x hx_orth
  rw [hx_quad, hx_norm] at hbound
  exact hbound

/-- **Lemma 1.1 (Principal Submatrix Embedding Form).**
Hereditary `1⊥`-interlacing for any principal submatrix `A ∘ (e, e)` given by `e : Fin m ↪ Fin n`. -/
theorem lemma1_1_principal_submatrix {n m : ℕ} (A : Fin n → Fin n → ℝ) (Λ : ℝ)
    (hA : OneSidedSpectralBound A Λ) (e : Fin m ↪ Fin n) :
    OneSidedSpectralBound (fun i j => A (e i) (e j)) Λ := by
  classical
  intro v hv_orth
  let U : Finset (Fin n) := Finset.univ.map e
  let vExt : Fin n → ℝ := fun k =>
    if h : ∃ i : Fin m, e i = k then v (Classical.choose h) else 0
  have hvExt_eval : ∀ i : Fin m, vExt (e i) = v i := by
    intro i
    have hex : ∃ j : Fin m, e j = e i := ⟨i, rfl⟩
    simp only [vExt, dif_pos hex]
    exact congrArg v (e.injective (Classical.choose_spec hex))
  have hU_orth : ∑ u ∈ U, vExt u = 0 := by
    simp only [U, Finset.sum_map, hvExt_eval, hv_orth]
  have hbound := lemma1_1_hereditary_interlacing A Λ hA U vExt hU_orth
  have hquad : (∑ u ∈ U, ∑ w ∈ U, vExt u * A u w * vExt w) =
      quadForm (fun i j => A (e i) (e j)) v := by
    unfold quadForm
    simp only [U, Finset.sum_map, hvExt_eval]
  have hnorm : (∑ u ∈ U, (vExt u) ^ 2) = ∑ i : Fin m, (v i) ^ 2 := by
    simp only [U, Finset.sum_map, hvExt_eval]
  rw [hquad, hnorm] at hbound
  exact hbound

/-- **Lemma 1.1 (Induced Graph Form).**
Centered spectral cap `λ_max(PAP) ≤ Λ` propagates hereditarily to every `inducedFinGraph G U`. -/
theorem lemma1_1_graph_interlacing {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Λ : ℝ) (hG : CenteredSpectralCap (adjMat G) Λ) (U : Finset (Fin n)) :
    CenteredSpectralCap (adjMat (inducedFinGraph G U)) Λ := by
  refine ⟨hG.1, ?_⟩
  have hadj : adjMat (inducedFinGraph G U) = fun i j => adjMat G (embedFin U i) (embedFin U j) := by
    funext i j
    rfl
  rw [hadj]
  exact lemma1_1_principal_submatrix (adjMat G) Λ hG.2 (embedFin U)

/-- **Lemma 1.1 (Dual Lower-Bound Interlacing).**
If `xᵀ A x ≥ μ ‖x‖₂²` for all `x ∈ 1_n^⊥`, then the same holds on every `U ⊆ Fin n`. -/
theorem lemma1_1_hereditary_interlacing_lower {n : ℕ} (A : Fin n → Fin n → ℝ) (μ : ℝ)
    (hA : ∀ x : Fin n → ℝ, (∑ i : Fin n, x i) = 0 → μ * ∑ i : Fin n, (x i) ^ 2 ≤ quadForm A x)
    (U : Finset (Fin n)) (v : Fin n → ℝ) (hv_orth : ∑ u ∈ U, v u = 0) :
    μ * ∑ u ∈ U, (v u) ^ 2 ≤ ∑ u ∈ U, ∑ w ∈ U, v u * A u w * v w := by
  have hneg : OneSidedSpectralBound (fun i j => -A i j) (-μ) := by
    intro x hx
    have h1 := hA x hx
    have hq : quadForm (fun i j => -A i j) x = -quadForm A x := by
      unfold quadForm
      simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [hq]
    linarith
  have h2 := lemma1_1_hereditary_interlacing (fun i j => -A i j) (-μ) hneg U v hv_orth
  have hq2 : (∑ u ∈ U, ∑ w ∈ U, v u * (-A u w) * v w) =
      -(∑ u ∈ U, ∑ w ∈ U, v u * A u w * v w) := by
    simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
  rw [hq2] at h2
  linarith

end Lemma1_1

section Prop1_2

/-- **Proposition 1.2(2) Auxiliary (Regular Graph Quadratic Bound).**
On a `d`-regular simple graph, `|xᵀ A x| ≤ d ‖x‖₂²` for all `x ∈ ℝⁿ` (hence `λ_1(A) = d`
with eigenvector `1_n`). -/
theorem prop1_2_regular_quad_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (hreg : ∀ i : Fin n, degIn G Finset.univ i = d) (x : Fin n → ℝ) :
    |quadForm (adjMat G) x| ≤ (d : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
  have hdeg : ∀ i : Fin n, ∑ j : Fin n, adjMat G i j = (d : ℝ) := by
    intro i
    rw [← degIn_cast_eq_sum_adjMat G Finset.univ i, hreg i]
  have h1 : |quadForm (adjMat G) x| ≤
      ∑ i : Fin n, ∑ j : Fin n, adjMat G i j * ((x i) ^ 2 + (x j) ^ 2) / 2 := by
    calc |quadForm (adjMat G) x|
        ≤ ∑ i : Fin n, |∑ j : Fin n, x i * adjMat G i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |x i * adjMat G i j * x j| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, adjMat G i j * ((x i) ^ 2 + (x j) ^ 2) / 2 := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          have ha : 0 ≤ adjMat G i j := adjMat_nonneg G i j
          rw [abs_mul, abs_mul, abs_of_nonneg ha]
          have hsq : 2 * (|x i| * |x j|) ≤ (x i) ^ 2 + (x j) ^ 2 := by
            have := sq_nonneg (|x i| - |x j|)
            nlinarith [sq_abs (x i), sq_abs (x j)]
          nlinarith
  have h2 : (∑ i : Fin n, ∑ j : Fin n, adjMat G i j * ((x i) ^ 2 + (x j) ^ 2) / 2) =
      (d : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, adjMat G i j * ((x i) ^ 2 + (x j) ^ 2) / 2) =
        (∑ i : Fin n, ∑ j : Fin n, adjMat G i j * (x i) ^ 2 / 2) +
        (∑ i : Fin n, ∑ j : Fin n, adjMat G i j * (x j) ^ 2 / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hsplit]
    have hA : (∑ i : Fin n, ∑ j : Fin n, adjMat G i j * (x i) ^ 2 / 2) =
        ((d : ℝ) / 2) * ∑ i : Fin n, (x i) ^ 2 := by
      have : ∀ i : Fin n, (∑ j : Fin n, adjMat G i j * (x i) ^ 2 / 2) =
          ((d : ℝ) / 2) * (x i) ^ 2 := by
        intro i
        have hpull : (∑ j : Fin n, adjMat G i j * (x i) ^ 2 / 2) =
            (∑ j : Fin n, adjMat G i j) * ((x i) ^ 2 / 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hpull, hdeg i]; ring
      simp_rw [this, ← Finset.mul_sum]
    have hB : (∑ i : Fin n, ∑ j : Fin n, adjMat G i j * (x j) ^ 2 / 2) =
        ((d : ℝ) / 2) * ∑ j : Fin n, (x j) ^ 2 := by
      rw [Finset.sum_comm]
      have : ∀ j : Fin n, (∑ i : Fin n, adjMat G i j * (x j) ^ 2 / 2) =
          ((d : ℝ) / 2) * (x j) ^ 2 := by
        intro j
        have hpull : (∑ i : Fin n, adjMat G i j * (x j) ^ 2 / 2) =
            (∑ i : Fin n, adjMat G j i) * ((x j) ^ 2 / 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => by rw [adjMat_symm G i j]; ring)
        rw [hpull, hdeg j]; ring
      simp_rw [this, ← Finset.mul_sum]
    rw [hA, hB]; ring
  linarith

/-- Explicit disconnected non-regular graph `K_r ⊔ K̄_r` on `Fin (2 * r)`. -/
def cliquePlusIso (r : ℕ) : SimpleGraph (Fin (2 * r)) where
  Adj i j := i.val < r ∧ j.val < r ∧ i ≠ j
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

instance cliquePlusIsoDecidable (r : ℕ) : DecidableRel (cliquePlusIso r).Adj :=
  fun i j => inferInstanceAs (Decidable (i.val < r ∧ j.val < r ∧ i ≠ j))

/-- Exact quadratic-form formula on `K_r ⊔ K̄_r`: `xᵀ A x = (∑_{i < r} x_i)^2 - ∑_{i < r} x_i^2`. -/
lemma cliquePlusIso_quadForm (r : ℕ) (x : Fin (2 * r) → ℝ) :
    quadForm (adjMat (cliquePlusIso r)) x =
      (∑ i ∈ Finset.univ.filter (fun k : Fin (2 * r) => k.val < r), x i) ^ 2 -
      ∑ i ∈ Finset.univ.filter (fun k : Fin (2 * r) => k.val < r), (x i) ^ 2 := by
  let K : Finset (Fin (2 * r)) := Finset.univ.filter (fun k : Fin (2 * r) => k.val < r)
  have hq : quadForm (adjMat (cliquePlusIso r)) x =
      ∑ i ∈ K, ∑ j ∈ K, (if i ≠ j then x i * x j else 0) := by
    unfold quadForm
    have houter : ∀ i : Fin (2 * r),
        (∑ j : Fin (2 * r), x i * adjMat (cliquePlusIso r) i j * x j) =
        if i ∈ K then ∑ j ∈ K, (if i ≠ j then x i * x j else 0) else 0 := by
      intro i
      by_cases hi : i ∈ K
      · have hir : i.val < r := (Finset.mem_filter.mp hi).2
        simp only [hi, ↓reduceIte]
        have hinner : ∀ j : Fin (2 * r),
            x i * adjMat (cliquePlusIso r) i j * x j =
            if j ∈ K then (if i ≠ j then x i * x j else 0) else 0 := by
          intro j
          by_cases hj : j ∈ K
          · have hjr : j.val < r := (Finset.mem_filter.mp hj).2
            simp only [hj, ↓reduceIte, adjMat, cliquePlusIso]
            by_cases hne : i ≠ j
            · simp [hir, hjr, hne]
            · simp [hne]
          · have hnr : ¬ j.val < r := by
              simpa [K] using hj
            simp [hj, adjMat, cliquePlusIso, hnr]
        simp_rw [hinner]
        rw [← Finset.sum_filter (p := fun j => j ∈ K)]
        simp
      · have hnr : ¬ i.val < r := by simpa [K] using hi
        simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero ?_
        intro j _
        simp [adjMat, cliquePlusIso, hnr]
    simp_rw [houter]
    rw [← Finset.sum_filter (p := fun i => i ∈ K)]
    simp
  rw [hq]
  have hsq : (∑ i ∈ K, x i) ^ 2 = ∑ i ∈ K, ∑ j ∈ K, x i * x j := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  rw [hsq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hdiag : (∑ j ∈ K, if i ≠ j then x i * x j else 0) + (x i) ^ 2 = ∑ j ∈ K, x i * x j := by
    have hsplit : ∀ j ∈ K, x i * x j = (if i ≠ j then x i * x j else 0) +
        (if j = i then (x i) ^ 2 else 0) := by
      intro j _
      by_cases hji : j = i
      · subst hji; simp [sq]
      · have hij : i ≠ j := Ne.symm hji
        simp [hij, hji]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp [hi]
  linarith

/-- **Proposition 1.2(3a) (Explicit Non-Regular Separation Witness `K_r ⊔ K̄_r`).**
For `n = 2r` (`r ≥ 2`):
1. The witness `x = 1_{K_r} - 1_{K̄_r}` lies in `1_n^⊥`, has `‖x‖₂² = 2r > 0`, and achieves
   Rayleigh quotient `(xᵀ A x) / ‖x‖₂² = (2r - 2) / 4 = (r - 1) / 2` (so `λ_max^⊥(A) ≥ (n - 2)/4`);
2. Every `y : Fin (2r) → ℝ` orthogonal to `1_{K_r}` satisfies `yᵀ A y ≤ 0` (certifying `λ_2(A) ≤ 0`);
3. Moreover, `λ_max^⊥(A) ≤ (r - 1)/2`, so `λ_max^⊥(A) = (n - 2)/4` exactly. -/
theorem prop1_2_disconnected_counterexample (r : ℕ) (hr : 2 ≤ r) :
    let G := cliquePlusIso r
    let x : Fin (2 * r) → ℝ := fun i => if i.val < r then 1 else -1
    (∑ i : Fin (2 * r), x i = 0) ∧
    (∑ i : Fin (2 * r), (x i) ^ 2 = (2 * r : ℝ)) ∧
    (quadForm (adjMat G) x / ∑ i : Fin (2 * r), (x i) ^ 2 = ((2 * r : ℝ) - 2) / 4) ∧
    (∀ y : Fin (2 * r) → ℝ,
      (∑ i ∈ Finset.univ.filter (fun k : Fin (2 * r) => k.val < r), y i) = 0 →
      quadForm (adjMat G) y ≤ 0) ∧
    OneSidedSpectralBound (adjMat G) (((2 * r : ℝ) - 2) / 4) := by
  intro G x
  let K : Finset (Fin (2 * r)) := Finset.univ.filter (fun k : Fin (2 * r) => k.val < r)
  let Kc : Finset (Fin (2 * r)) := Finset.univ.filter (fun k : Fin (2 * r) => ¬ k.val < r)
  have hK_card : K.card = r := by
    have hbij : K.card = (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r)) ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
      · intro j _
        exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩
    simpa using hbij
  have hKc_card : Kc.card = r := by
    have hdisj : Disjoint K Kc := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : K ∪ Kc = Finset.univ := by
      ext i; simp only [K, Kc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    have hsum : K.card + Kc.card = 2 * r := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hx_orth : ∑ i : Fin (2 * r), x i = 0 := by
    have hsplit : ∑ i : Fin (2 * r), x i = (∑ i ∈ K, x i) + (∑ i ∈ Kc, x i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * r) => k.val < r)]
    rw [hsplit]
    have h1 : ∑ i ∈ K, x i = (r : ℝ) := by
      have : ∀ i ∈ K, x i = 1 := fun i hi => if_pos (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, hK_card, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ Kc, x i = -(r : ℝ) := by
      have : ∀ i ∈ Kc, x i = -1 := fun i hi => if_neg (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, hKc_card, nsmul_eq_mul]; ring
    rw [h1, h2]; ring
  have hx_norm : ∑ i : Fin (2 * r), (x i) ^ 2 = (2 * r : ℝ) := by
    have hsq : ∀ i : Fin (2 * r), (x i) ^ 2 = 1 := by
      intro i; dsimp [x]; split_ifs <;> norm_num
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_cast
  have hx_quad : quadForm (adjMat G) x = (r : ℝ) ^ 2 - (r : ℝ) := by
    rw [cliquePlusIso_quadForm]
    have h1 : ∑ i ∈ K, x i = (r : ℝ) := by
      have : ∀ i ∈ K, x i = 1 := fun i hi => if_pos (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, hK_card, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ K, (x i) ^ 2 = (r : ℝ) := by
      have : ∀ i ∈ K, (x i) ^ 2 = 1 := fun i hi => by
        simp [x, (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hK_card, nsmul_eq_mul, mul_one]
    rw [h1, h2]
  have hx_rayleigh : quadForm (adjMat G) x / ∑ i : Fin (2 * r), (x i) ^ 2 =
      ((2 * r : ℝ) - 2) / 4 := by
    rw [hx_quad, hx_norm]
    have hrpos : (r : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hlam2 : ∀ y : Fin (2 * r) → ℝ, (∑ i ∈ K, y i) = 0 → quadForm (adjMat G) y ≤ 0 := by
    intro y hy
    rw [cliquePlusIso_quadForm, hy]
    have hnonneg : 0 ≤ ∑ i ∈ K, (y i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (y i))
    linarith
  have hupper : OneSidedSpectralBound (adjMat G) (((2 * r : ℝ) - 2) / 4) := by
    intro y hy
    rw [cliquePlusIso_quadForm]
    have hsplit : ∑ i : Fin (2 * r), y i = (∑ i ∈ K, y i) + (∑ i ∈ Kc, y i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * r) => k.val < r)]
    have hsplit2 : ∑ i : Fin (2 * r), (y i) ^ 2 =
        (∑ i ∈ K, (y i) ^ 2) + (∑ i ∈ Kc, (y i) ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * r) => k.val < r)]
    have hsum_eq : ∑ i ∈ Kc, y i = -(∑ i ∈ K, y i) := by linarith
    -- Cauchy-Schwarz on K and Kc: (∑_K y)^2 ≤ r ∑_K y^2 and (∑_Kc y)^2 ≤ r ∑_Kc y^2
    have hcsK : (∑ i ∈ K, y i) ^ 2 ≤ (r : ℝ) * ∑ i ∈ K, (y i) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq K y
      rwa [hK_card] at this
    have hcsKc : (∑ i ∈ Kc, y i) ^ 2 ≤ (r : ℝ) * ∑ i ∈ Kc, (y i) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq Kc y
      rwa [hKc_card] at this
    rw [hsum_eq, neg_sq] at hcsKc
    -- Therefore (∑_K y)^2 ≤ (r/2) * (∑_K y^2 + ∑_Kc y^2), and -∑_K y^2 ≤ -(1/r) (∑_K y)^2
    have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
    have hcs_avg : (∑ i ∈ K, y i) ^ 2 ≤
        ((r : ℝ) / 2) * ((∑ i ∈ K, (y i) ^ 2) + (∑ i ∈ Kc, (y i) ^ 2)) := by linarith
    have hsub : ((r : ℝ) - 1) / (r : ℝ) * (∑ i ∈ K, y i) ^ 2 ≤
        (((2 * r : ℝ) - 2) / 4) * ((∑ i ∈ K, (y i) ^ 2) + (∑ i ∈ Kc, (y i) ^ 2)) := by
      have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcs_avg (div_nonneg hr1 hrpos.le)
      have hcoeff : ((r : ℝ) - 1) / (r : ℝ) * ((r : ℝ) / 2) = ((2 * r : ℝ) - 2) / 4 := by
        field_simp; ring
      rwa [← mul_assoc, hcoeff] at hmul
    have h1 : (∑ i ∈ K, y i) ^ 2 - ∑ i ∈ K, (y i) ^ 2 ≤
        ((r : ℝ) - 1) / (r : ℝ) * (∑ i ∈ K, y i) ^ 2 := by
      have hdiv : (∑ i ∈ K, y i) ^ 2 / (r : ℝ) ≤ ∑ i ∈ K, (y i) ^ 2 := by
        rw [div_le_iff₀ hrpos]; linarith
      have hid : ((r : ℝ) - 1) / (r : ℝ) * (∑ i ∈ K, y i) ^ 2 =
          (∑ i ∈ K, y i) ^ 2 - (∑ i ∈ K, y i) ^ 2 / (r : ℝ) := by
        field_simp
      linarith
    rw [hsplit2]
    linarith
  exact ⟨hx_orth, hx_norm, hx_rayleigh, hlam2, hupper⟩

end Prop1_2

end SpectralAKS
