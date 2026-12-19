import SpectralAKS.Defs

/-!
# Bonus (Theorem 2(a)): Deterministic Paley Join `G_BP(q_1, q_2) = P(q_1) ∨ P(q_2)`

Formalizes the exact algebraic centered-spectrum decomposition, strict non-regularity,
and cut discrepancy of the deterministic Paley join `G_BP(q_1, q_2)` from
`PROOFS_SPECTRAL_AKS.md` Theorem 2(a) & `AUDIT_SPRINT1_F3.md` §3.2(4):
- `IsPaleySRG`: algebraic strongly regular Paley graph specification
  (`(q-1)/2`-regular, `A^2 + A - ((q-1)/4) I = ((q-1)/4) J` on `1_q^⊥`).
- `paley_srg_spectrum_bounds`: 8-line Cauchy-Schwarz proof that every `u ∈ 1_q^⊥` obeys
  `((-1 - √q)/2) ‖u‖₂² ≤ uᵀ A u ≤ ((√q - 1)/2) ‖u‖₂²`.
- `graphJoin`: explicit graph join `P₁ ∨ P₂` on `Fin (q₁ + q₂)`.
- `theorem2a_paley_join_spectrum`: exact orthogonal decomposition `1_n^⊥ = V₁ ⊕ V₂ ⊕ span(z)`
  proving `λ_max(PAP) ≤ (√q₂ - 1)/2 < (1/2)√n`, `λ_min(PAP) ≥ min(-q₁q₂/n - 1/2, -(√q₂+1)/2)`,
  exact attainment `zᵀ A z / ‖z‖₂² = -q₁q₂/n - 1/2`, exact degree gap `Δ - δ = (q₂ - q₁)/2`,
  and exact cut discrepancy `e(A₁, A₂) - d(G_BP) q₁ q₂ = q₁ q₂ (1/2 - q₁q₂/(n(n-1))) > (1/5) q₁ q₂`.
-/

open Finset BigOperators

namespace SpectralAKS

section PaleySRG

/-- Algebraic Paley strongly regular graph predicate on `Fin q`:
`(q - 1) / 2`-regular and satisfying `‖A u‖₂² + uᵀ A u = ((q - 1)/4) ‖u‖₂²` on `1_q^⊥`
(the exact quadratic form of `A^2 + A - ((q-1)/4) I = ((q-1)/4) J`). -/
structure IsPaleySRG {q : ℕ} (P : SimpleGraph (Fin q)) [DecidableRel P.Adj] : Prop where
  reg : ∀ i : Fin q, (degIn P Finset.univ i : ℝ) = ((q : ℝ) - 1) / 2
  srg_orth : ∀ u : Fin q → ℝ, (∑ i : Fin q, u i) = 0 →
    (∑ i : Fin q, (matVec (adjMat P) u i) ^ 2) + quadForm (adjMat P) u =
      (((q : ℝ) - 1) / 4) * ∑ i : Fin q, (u i) ^ 2

/-- Cauchy-Schwarz inequality `(∑ a_i b_i)^2 ≤ (∑ a_i^2) (∑ b_i^2)`. -/
lemma sq_sum_mul_le_sum_sq_mul_sum_sq {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
        (a i) ^ 2 * (∑ j ∈ s, (b j) ^ 2) -
        2 * (a i * b i) * (∑ j ∈ s, a j * b j) +
        (b i) ^ 2 * (∑ j ∈ s, (a j) ^ 2) := by
      intro i _
      have ht : ∀ j ∈ s, (a i * b j - a j * b i) ^ 2 =
          (a i) ^ 2 * (b j) ^ 2 - 2 * (a i * b i) * (a j * b j) + (b i) ^ 2 * (a j) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sq]
    ring
  linarith

/-- **Paley Spectrum Envelope (Pure Algebraic Proof).**
Every Paley SRG on `Fin q` satisfies `((-1 - √q)/2) ‖u‖₂² ≤ uᵀ A u ≤ ((√q - 1)/2) ‖u‖₂²`
for all `u ∈ 1_q^⊥`. -/
theorem paley_srg_spectrum_bounds {q : ℕ} (P : SimpleGraph (Fin q)) [DecidableRel P.Adj]
    (hP : IsPaleySRG P) (u : Fin q → ℝ) (hu : ∑ i : Fin q, u i = 0) :
    ((-1 - Real.sqrt (q : ℝ)) / 2) * (∑ i : Fin q, (u i) ^ 2) ≤ quadForm (adjMat P) u ∧
    quadForm (adjMat P) u ≤ ((Real.sqrt (q : ℝ) - 1) / 2) * (∑ i : Fin q, (u i) ^ 2) := by
  set Q : ℝ := quadForm (adjMat P) u
  set N : ℝ := ∑ i : Fin q, (u i) ^ 2
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
  have hcs : Q ^ 2 ≤ N * ∑ i : Fin q, (matVec (adjMat P) u i) ^ 2 := by
    dsimp [Q, N]
    rw [quadForm_eq_sum_matVec]
    exact sq_sum_mul_le_sum_sq_mul_sum_sq Finset.univ u (matVec (adjMat P) u)
  have hsrg := hP.srg_orth u hu
  have hquad : (Q + (1 / 2) * N) ^ 2 ≤ ((Real.sqrt (q : ℝ) / 2) * N) ^ 2 := by
    have hsq_q : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
    have h1 : Q ^ 2 ≤ N * ((((q : ℝ) - 1) / 4) * N - Q) := by
      have hA2 : ∑ i : Fin q, (matVec (adjMat P) u i) ^ 2 = (((q : ℝ) - 1) / 4) * N - Q := by
        dsimp [Q, N]; linarith
      rw [hA2] at hcs; exact hcs
    have h2 : ((Real.sqrt (q : ℝ) / 2) * N) ^ 2 = ((q : ℝ) / 4) * N ^ 2 := by
      rw [mul_pow, div_pow, hsq_q]; ring
    rw [h2]; nlinarith
  have habs : |Q + (1 / 2) * N| ≤ (Real.sqrt (q : ℝ) / 2) * N :=
    abs_le_of_sq_le_sq hquad (by positivity)
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  constructor <;> linarith

end PaleySRG

section PaleyJoinConstruction

/-- Explicit graph join `P₁ ∨ P₂` on `Fin (q₁ + q₂)` (with parts `A₁ = {i < q₁}`, `A₂ = {i ≥ q₁}`). -/
def graphJoin {q₁ q₂ : ℕ} (P₁ : SimpleGraph (Fin q₁)) (P₂ : SimpleGraph (Fin q₂)) :
    SimpleGraph (Fin (q₁ + q₂)) where
  Adj i j :=
    if h1 : i.val < q₁ then
      if h2 : j.val < q₁ then P₁.Adj ⟨i.val, h1⟩ ⟨j.val, h2⟩ else True
    else
      if h2 : j.val < q₁ then True
      else P₂.Adj ⟨i.val - q₁, by omega⟩ ⟨j.val - q₁, by omega⟩
  symm := ⟨fun i j h => by
    by_cases h1 : i.val < q₁ <;> by_cases h2 : j.val < q₁
    · simp only [h1, h2, ↓reduceDIte] at h ⊢; exact (P₁.adj_comm _ _).mp h
    · simp only [h1, h2, ↓reduceDIte]
    · simp only [h1, h2, ↓reduceDIte]
    · simp only [h1, h2, ↓reduceDIte] at h ⊢; exact (P₂.adj_comm _ _).mp h⟩
  loopless := ⟨fun i h => by
    by_cases h1 : i.val < q₁
    · simp only [h1, ↓reduceDIte] at h; exact P₁.loopless.irrefl _ h
    · simp only [h1, ↓reduceDIte] at h; exact P₂.loopless.irrefl _ h⟩

instance graphJoinDecidable {q₁ q₂ : ℕ} (P₁ : SimpleGraph (Fin q₁)) (P₂ : SimpleGraph (Fin q₂))
    [DecidableRel P₁.Adj] [DecidableRel P₂.Adj] :
    DecidableRel (graphJoin P₁ P₂).Adj := by
  intro i j
  unfold graphJoin
  dsimp only
  split_ifs <;> infer_instance

/-- Left injection `Fin q₁ → Fin (q₁ + q₂)`. -/
def inLeft {q₁ q₂ : ℕ} (a : Fin q₁) : Fin (q₁ + q₂) :=
  Fin.castAdd q₂ a

/-- Right injection `Fin q₂ → Fin (q₁ + q₂)`. -/
def inRight {q₁ q₂ : ℕ} (b : Fin q₂) : Fin (q₁ + q₂) :=
  Fin.natAdd q₁ b

/-- Splitting any sum over `Fin (q₁ + q₂)` into left block `Fin q₁` and right block `Fin q₂`. -/
lemma sum_fin_add_split {q₁ q₂ : ℕ} (f : Fin (q₁ + q₂) → ℝ) :
    (∑ i : Fin (q₁ + q₂), f i) = (∑ a : Fin q₁, f (inLeft a)) + (∑ b : Fin q₂, f (inRight b)) :=
  Fin.sum_univ_add f

/-- Exact block quadratic form of `graphJoin P₁ P₂`:
`xᵀ A x = x₁ᵀ A_{P₁} x₁ + x₂ᵀ A_{P₂} x₂ + 2 (∑ x₁) (∑ x₂)`. -/
lemma graphJoin_quadForm {q₁ q₂ : ℕ}
    (P₁ : SimpleGraph (Fin q₁)) (P₂ : SimpleGraph (Fin q₂))
    [DecidableRel P₁.Adj] [DecidableRel P₂.Adj] (x : Fin (q₁ + q₂) → ℝ) :
    quadForm (adjMat (graphJoin P₁ P₂)) x =
      quadForm (adjMat P₁) (fun a => x (inLeft a)) +
      quadForm (adjMat P₂) (fun b => x (inRight b)) +
      2 * (∑ a : Fin q₁, x (inLeft a)) * (∑ b : Fin q₂, x (inRight b)) := by
  unfold quadForm
  rw [sum_fin_add_split]
  simp_rw [sum_fin_add_split]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hLL : (∑ a : Fin q₁, ∑ a' : Fin q₁,
      x (inLeft a) * adjMat (graphJoin P₁ P₂) (inLeft a) (inLeft a') * x (inLeft a')) =
      ∑ a : Fin q₁, ∑ a' : Fin q₁, x (inLeft a) * adjMat P₁ a a' * x (inLeft a') := by
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    simp [adjMat, graphJoin, inLeft, a.isLt, a'.isLt]
  have hRR : (∑ b : Fin q₂, ∑ b' : Fin q₂,
      x (inRight b) * adjMat (graphJoin P₁ P₂) (inRight b) (inRight b') * x (inRight b')) =
      ∑ b : Fin q₂, ∑ b' : Fin q₂, x (inRight b) * adjMat P₂ b b' * x (inRight b') := by
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
    have hb1 : ¬ (q₁ + b.val) < q₁ := by omega
    have hb2 : ¬ (q₁ + b'.val) < q₁ := by omega
    have hadj : (graphJoin P₁ P₂).Adj (inRight b) (inRight b') ↔ P₂.Adj b b' := by
      simp only [graphJoin, inRight, Fin.val_natAdd, dif_neg hb1, dif_neg hb2]
      have hf1 : (⟨q₁ + b.val - q₁, by omega⟩ : Fin q₂) = b := Fin.ext (by dsimp; omega)
      have hf2 : (⟨q₁ + b'.val - q₁, by omega⟩ : Fin q₂) = b' := Fin.ext (by dsimp; omega)
      rw [hf1, hf2]
    simp only [adjMat, hadj]
  have hLR : (∑ a : Fin q₁, ∑ b : Fin q₂,
      x (inLeft a) * adjMat (graphJoin P₁ P₂) (inLeft a) (inRight b) * x (inRight b)) =
      (∑ a : Fin q₁, x (inLeft a)) * (∑ b : Fin q₂, x (inRight b)) := by
    have h1 : ∀ a : Fin q₁, ∀ b : Fin q₂,
        x (inLeft a) * adjMat (graphJoin P₁ P₂) (inLeft a) (inRight b) * x (inRight b) =
        x (inLeft a) * x (inRight b) := by
      intro a b
      have hb : ¬ (q₁ + b.val) < q₁ := by omega
      simp [adjMat, graphJoin, inLeft, inRight, a.isLt, hb]
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
  have hRL : (∑ b : Fin q₂, ∑ a : Fin q₁,
      x (inRight b) * adjMat (graphJoin P₁ P₂) (inRight b) (inLeft a) * x (inLeft a)) =
      (∑ a : Fin q₁, x (inLeft a)) * (∑ b : Fin q₂, x (inRight b)) := by
    have h1 : ∀ b : Fin q₂, ∀ a : Fin q₁,
        x (inRight b) * adjMat (graphJoin P₁ P₂) (inRight b) (inLeft a) * x (inLeft a) =
        x (inRight b) * x (inLeft a) := by
      intro b a
      have hb : ¬ (q₁ + b.val) < q₁ := by omega
      simp [adjMat, graphJoin, inLeft, inRight, a.isLt, hb]
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hLL, hRR, hLR, hRL]; ring

/-- Quadratic form centering identity on any `d`-regular symmetric graph `P` on `Fin q`:
for any `y : Fin q → ℝ` and constant shift `c`, `(y + c 1)ᵀ A (y + c 1) = yᵀ A y + c^2 q d`
whenever `∑ y = 0`. -/
lemma regular_quadForm_shift {q : ℕ} (P : SimpleGraph (Fin q)) [DecidableRel P.Adj]
    (d : ℝ) (hreg : ∀ i : Fin q, (degIn P Finset.univ i : ℝ) = d)
    (y : Fin q → ℝ) (hy : ∑ i : Fin q, y i = 0) (c : ℝ) :
    quadForm (adjMat P) (fun i => y i + c) = quadForm (adjMat P) y + c ^ 2 * (q : ℝ) * d := by
  have hrow : ∀ i : Fin q, ∑ j : Fin q, adjMat P i j = d := fun i => by
    rw [← degIn_cast_eq_sum_adjMat P Finset.univ i, hreg i]
  unfold quadForm
  have hexp : ∀ i j : Fin q, (y i + c) * adjMat P i j * (y j + c) =
      y i * adjMat P i j * y j + c * (y i * adjMat P i j) +
      c * (adjMat P i j * y j) + c ^ 2 * adjMat P i j := fun _ _ => by ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin q, ∑ j : Fin q, c * (y i * adjMat P i j) = 0 := by
    have hinner : ∀ i : Fin q, ∑ j : Fin q, c * (y i * adjMat P i j) = c * d * y i := by
      intro i
      have : ∀ j : Fin q, c * (y i * adjMat P i j) = (c * y i) * adjMat P i j := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, hrow i]; ring
    simp_rw [hinner, ← Finset.mul_sum, hy, mul_zero]
  have h2 : ∑ i : Fin q, ∑ j : Fin q, c * (adjMat P i j * y j) = 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin q, ∑ i : Fin q, c * (adjMat P i j * y j) = c * d * y j := by
      intro j
      have : ∀ i : Fin q, c * (adjMat P i j * y j) = (c * y j) * adjMat P j i := by
        intro i; rw [adjMat_symm P i j]; ring
      simp_rw [this, ← Finset.mul_sum, hrow j]; ring
    simp_rw [hinner, ← Finset.mul_sum, hy, mul_zero]
  have h3 : ∑ i : Fin q, ∑ j : Fin q, c ^ 2 * adjMat P i j = c ^ 2 * (q : ℝ) * d := by
    have hinner : ∀ i : Fin q, ∑ j : Fin q, c ^ 2 * adjMat P i j = c ^ 2 * d := by
      intro i; rw [← Finset.mul_sum, hrow i]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [h1, h2, h3]; ring

/-- **Theorem 2(a) (Deterministic Paley Join `G_BP(q₁, q₂) = P(q₁) ∨ P(q₂)` — Exact Spectrum,
Non-Regularity, & Cut Discrepancy).**
Matches `PROOFS_SPECTRAL_AKS.md` Theorem 2(a) & `AUDIT_SPRINT1_F3.md` §3.2(4) verbatim:
for `5 ≤ q₁ < q₂`, `n = q₁ + q₂`, and any Paley SRGs `P₁, P₂`:
1. `CenteredSpectralCap (adjMat G) ((√q₂ - 1)/2)` with `(√q₂ - 1)/2 < (1/2)√n`;
2. Every `x ∈ 1_n^⊥` obeys `xᵀ A x ≥ min(-q₁q₂/n - 1/2, -(√q₂ + 1)/2) ‖x‖₂²`;
3. Explicit witness `z = q₂ 1_{A₁} - q₁ 1_{A₂} ∈ 1_n^⊥` achieves exact Rayleigh quotient
   `zᵀ A z / ‖z‖₂² = -q₁q₂/n - 1/2`;
4. Strict non-regularity: every `a ∈ A₁` has degree `(q₁ - 1)/2 + q₂`, every `b ∈ A₂` has
   degree `(q₂ - 1)/2 + q₁`, giving `Δ - δ = (q₂ - q₁)/2`;
5. Exact cut discrepancy:
   `q₁ q₂ - d(G) q₁ q₂ = q₁ q₂ (1/2 - q₁q₂/(n(n-1))) ≥ ((n - 2)/(4(n - 1))) q₁ q₂ > (1/5) q₁ q₂`. -/
theorem theorem2a_paley_join_spectrum {q₁ q₂ : ℕ}
    (hq₁ : 5 ≤ q₁) (hq₁₂ : q₁ < q₂)
    (P₁ : SimpleGraph (Fin q₁)) (P₂ : SimpleGraph (Fin q₂))
    [DecidableRel P₁.Adj] [DecidableRel P₂.Adj]
    (hP₁ : IsPaleySRG P₁) (hP₂ : IsPaleySRG P₂) :
    let G := graphJoin P₁ P₂
    let n : ℕ := q₁ + q₂
    let z : Fin n → ℝ := fun i => if i.val < q₁ then (q₂ : ℝ) else -(q₁ : ℝ)
    CenteredSpectralCap (adjMat G) ((Real.sqrt (q₂ : ℝ) - 1) / 2) ∧
    ((Real.sqrt (q₂ : ℝ) - 1) / 2 < (1 / 2) * Real.sqrt (n : ℝ)) ∧
    (∀ x : Fin n → ℝ, (∑ i : Fin n, x i) = 0 →
      min (-(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2) (-(Real.sqrt (q₂ : ℝ) + 1) / 2) *
        (∑ i : Fin n, (x i) ^ 2) ≤ quadForm (adjMat G) x) ∧
    ((∑ i : Fin n, z i) = 0 ∧
      quadForm (adjMat G) z / (∑ i : Fin n, (z i) ^ 2) =
        -(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2) ∧
    ((∀ a : Fin q₁, (degIn G Finset.univ (inLeft a) : ℝ) = ((q₁ : ℝ) - 1) / 2 + (q₂ : ℝ)) ∧
     (∀ b : Fin q₂, (degIn G Finset.univ (inRight b) : ℝ) = ((q₂ : ℝ) - 1) / 2 + (q₁ : ℝ)) ∧
     ((((q₁ : ℝ) - 1) / 2 + (q₂ : ℝ)) - (((q₂ : ℝ) - 1) / 2 + (q₁ : ℝ)) =
        ((q₂ : ℝ) - (q₁ : ℝ)) / 2)) ∧
    ((q₁ : ℝ) * (q₂ : ℝ) - combDensity G Finset.univ * ((q₁ : ℝ) * (q₂ : ℝ)) =
        (q₁ : ℝ) * (q₂ : ℝ) * (1 / 2 - (q₁ : ℝ) * (q₂ : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ∧
     ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1)) * ((q₁ : ℝ) * (q₂ : ℝ)) ≤
        (q₁ : ℝ) * (q₂ : ℝ) - combDensity G Finset.univ * ((q₁ : ℝ) * (q₂ : ℝ)) ∧
     (1 / 5 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) <
        (q₁ : ℝ) * (q₂ : ℝ) - combDensity G Finset.univ * ((q₁ : ℝ) * (q₂ : ℝ))) := by
  intro G n z
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
  have hq2_gt5 : 5 < q₂ := lt_of_le_of_lt hq₁ hq₁₂
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by positivity
  have hq1_lt_q2 : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₁₂
  have hn_eq : (n : ℝ) = (q₁ : ℝ) + (q₂ : ℝ) := by dsimp [n]; rw [Nat.cast_add]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq1_lt_sq2 : Real.sqrt (q₁ : ℝ) < Real.sqrt (q₂ : ℝ) :=
    Real.sqrt_lt_sqrt hq1_pos.le hq1_lt_q2
  have hsq2_gt1 : 1 < Real.sqrt (q₂ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (5 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (lt_of_le_of_lt hq₁ hq₁₂)
    linarith
  -- Core orthogonal decomposition for any x ∈ 1_n^⊥:
  -- x = (u, v) + c * z, where ∑ u = 0, ∑ v = 0, and
  -- ‖x‖² = ‖u‖² + ‖v‖² + c² n q₁ q₂,
  -- xᵀ A x = uᵀ A₁ u + vᵀ A₂ v + (-q₁q₂/n - 1/2) (c² n q₁ q₂)
  have hdecomp : ∀ x : Fin n → ℝ, (∑ i : Fin n, x i) = 0 →
      ∃ (u : Fin q₁ → ℝ) (v : Fin q₂ → ℝ) (c : ℝ),
        (∑ a : Fin q₁, u a = 0) ∧
        (∑ b : Fin q₂, v b = 0) ∧
        (∑ i : Fin n, (x i) ^ 2 =
          (∑ a : Fin q₁, (u a) ^ 2) + (∑ b : Fin q₂, (v b) ^ 2) +
            c ^ 2 * (n : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ∧
        (quadForm (adjMat G) x =
          quadForm (adjMat P₁) u + quadForm (adjMat P₂) v +
            (-(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2) *
              (c ^ 2 * (n : ℝ) * (q₁ : ℝ) * (q₂ : ℝ))) := by
    intro x hx
    set S₁ : ℝ := ∑ a : Fin q₁, x (inLeft a)
    set S₂ : ℝ := ∑ b : Fin q₂, x (inRight b)
    have hS12 : S₁ + S₂ = 0 := by rw [← sum_fin_add_split x]; exact hx
    set c : ℝ := S₁ / ((q₁ : ℝ) * (q₂ : ℝ))
    let u : Fin q₁ → ℝ := fun a => x (inLeft a) - c * (q₂ : ℝ)
    let v : Fin q₂ → ℝ := fun b => x (inRight b) + c * (q₁ : ℝ)
    have hu_orth : ∑ a : Fin q₁, u a = 0 := by
      dsimp [u]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      change S₁ - (q₁ : ℝ) * (c * (q₂ : ℝ)) = 0
      dsimp [c]; field_simp; ring
    have hv_orth : ∑ b : Fin q₂, v b = 0 := by
      dsimp [v]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      change S₂ + (q₂ : ℝ) * (c * (q₁ : ℝ)) = 0
      have h1 : (q₂ : ℝ) * (c * (q₁ : ℝ)) = S₁ := by dsimp [c]; field_simp
      linarith
    have hxL : (fun a : Fin q₁ => x (inLeft a)) = fun a => u a + c * (q₂ : ℝ) := by
      funext a; dsimp [u]; ring
    have hxR : (fun b : Fin q₂ => x (inRight b)) = fun b => v b + (-c * (q₁ : ℝ)) := by
      funext b; dsimp [v]; ring
    have hnorm : ∑ i : Fin n, (x i) ^ 2 =
        (∑ a : Fin q₁, (u a) ^ 2) + (∑ b : Fin q₂, (v b) ^ 2) +
          c ^ 2 * (n : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by
      rw [sum_fin_add_split (fun i => (x i) ^ 2)]
      have hL : ∑ a : Fin q₁, (x (inLeft a)) ^ 2 =
          (∑ a : Fin q₁, (u a) ^ 2) + (q₁ : ℝ) * (c * (q₂ : ℝ)) ^ 2 := by
        have ht : ∀ a : Fin q₁, (x (inLeft a)) ^ 2 =
            (u a) ^ 2 + 2 * (c * (q₂ : ℝ)) * u a + (c * (q₂ : ℝ)) ^ 2 := fun a => by
          have := congrFun hxL a; rw [this]; ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hu_orth, mul_zero, add_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hR : ∑ b : Fin q₂, (x (inRight b)) ^ 2 =
          (∑ b : Fin q₂, (v b) ^ 2) + (q₂ : ℝ) * (c * (q₁ : ℝ)) ^ 2 := by
        have ht : ∀ b : Fin q₂, (x (inRight b)) ^ 2 =
            (v b) ^ 2 - 2 * (c * (q₁ : ℝ)) * v b + (c * (q₁ : ℝ)) ^ 2 := fun b => by
          have := congrFun hxR b; rw [this]; ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv_orth,
            mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hL, hR, hn_eq]; ring
    have hquad : quadForm (adjMat G) x =
        quadForm (adjMat P₁) u + quadForm (adjMat P₂) v +
          (-(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2) *
            (c ^ 2 * (n : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) := by
      rw [graphJoin_quadForm P₁ P₂ x, hxL, hxR]
      rw [regular_quadForm_shift P₁ (((q₁ : ℝ) - 1) / 2) hP₁.reg u hu_orth (c * (q₂ : ℝ))]
      rw [regular_quadForm_shift P₂ (((q₂ : ℝ) - 1) / 2) hP₂.reg v hv_orth (-c * (q₁ : ℝ))]
      have hsumL : ∑ a : Fin q₁, (u a + c * (q₂ : ℝ)) = c * (q₁ : ℝ) * (q₂ : ℝ) := by
        rw [Finset.sum_add_distrib, hu_orth, zero_add, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
      have hsumR : ∑ b : Fin q₂, (v b + -c * (q₁ : ℝ)) = -c * (q₁ : ℝ) * (q₂ : ℝ) := by
        rw [Finset.sum_add_distrib, hv_orth, zero_add, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hsumL, hsumR]
      have halg : (c * (q₂ : ℝ)) ^ 2 * (q₁ : ℝ) * (((q₁ : ℝ) - 1) / 2) +
          (-c * (q₁ : ℝ)) ^ 2 * (q₂ : ℝ) * (((q₂ : ℝ) - 1) / 2) +
          2 * (c * (q₁ : ℝ) * (q₂ : ℝ)) * (-c * (q₁ : ℝ) * (q₂ : ℝ)) =
          (-(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2) *
            (c ^ 2 * (n : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) := by
        field_simp [hn_pos.ne']
        rw [hn_eq]; ring
      linarith
    exact ⟨u, v, c, hu_orth, hv_orth, hnorm, hquad⟩
  -- Part 1: CenteredSpectralCap at (√q₂ - 1)/2 < (1/2) √n
  have hcap_max : CenteredSpectralCap (adjMat G) ((Real.sqrt (q₂ : ℝ) - 1) / 2) := by
    refine ⟨by linarith, fun x hx => ?_⟩
    rcases hdecomp x hx with ⟨u, v, c, hu, hv, hnorm, hquad⟩
    have hb1 := (paley_srg_spectrum_bounds P₁ hP₁ u hu).2
    have hb2 := (paley_srg_spectrum_bounds P₂ hP₂ v hv).2
    have hNu : 0 ≤ ∑ a : Fin q₁, (u a) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hNv : 0 ≤ ∑ b : Fin q₂, (v b) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hNz : 0 ≤ c ^ 2 * (n : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by positivity
    have hlamz_le : -(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2 ≤ (Real.sqrt (q₂ : ℝ) - 1) / 2 := by
      have hnonneg : 0 ≤ (q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) := by positivity
      have hneg : -(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) = -((q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ)) := by ring
      linarith
    rw [hquad, hnorm]
    nlinarith
  have hlt_half_sqrtn : (Real.sqrt (q₂ : ℝ) - 1) / 2 < (1 / 2) * Real.sqrt (n : ℝ) := by
    have h1 : Real.sqrt (q₂ : ℝ) < Real.sqrt (n : ℝ) :=
      Real.sqrt_lt_sqrt hq2_pos.le (by linarith)
    linarith
  -- Part 2: Exact centered lower bound
  have hmin_lb : ∀ x : Fin n → ℝ, (∑ i : Fin n, x i) = 0 →
      min (-(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2) (-(Real.sqrt (q₂ : ℝ) + 1) / 2) *
        (∑ i : Fin n, (x i) ^ 2) ≤ quadForm (adjMat G) x := by
    intro x hx
    rcases hdecomp x hx with ⟨u, v, c, hu, hv, hnorm, hquad⟩
    have hb1 := (paley_srg_spectrum_bounds P₁ hP₁ u hu).1
    have hb2 := (paley_srg_spectrum_bounds P₂ hP₂ v hv).1
    have hNu : 0 ≤ ∑ a : Fin q₁, (u a) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hNv : 0 ≤ ∑ b : Fin q₂, (v b) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hNz : 0 ≤ c ^ 2 * (n : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by positivity
    set m_min : ℝ := min (-(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2) (-(Real.sqrt (q₂ : ℝ) + 1) / 2)
    have hm_z : m_min ≤ -(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2 := min_le_left _ _
    have hm_2 : m_min ≤ (-1 - Real.sqrt (q₂ : ℝ)) / 2 := by
      have h := min_le_right (-(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2) (-(Real.sqrt (q₂ : ℝ) + 1) / 2)
      linarith
    have hm_1 : m_min ≤ (-1 - Real.sqrt (q₁ : ℝ)) / 2 := by linarith
    rw [hquad, hnorm]
    nlinarith
  -- Part 3: Explicit attainment on z = q₂ 1_{A₁} - q₁ 1_{A₂}
  have hz_prop : (∑ i : Fin n, z i) = 0 ∧
      quadForm (adjMat G) z / (∑ i : Fin n, (z i) ^ 2) =
        -(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2 := by
    have hzL : ∀ a : Fin q₁, z (inLeft a) = (q₂ : ℝ) := fun a => if_pos a.isLt
    have hzR : ∀ b : Fin q₂, z (inRight b) = -(q₁ : ℝ) := fun b =>
      if_neg (by show ¬ (q₁ + b.val < q₁); omega)
    have hz_orth : ∑ i : Fin n, z i = 0 := by
      rw [sum_fin_add_split]
      simp_rw [hzL, hzR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hz_norm : ∑ i : Fin n, (z i) ^ 2 = (n : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by
      rw [sum_fin_add_split (fun i => (z i) ^ 2)]
      simp_rw [hzL, hzR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_eq]
      ring
    have hz_quad : quadForm (adjMat G) z =
        (-(q₁ : ℝ) * (q₂ : ℝ) / (n : ℝ) - 1 / 2) * ((n : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) := by
      rw [graphJoin_quadForm P₁ P₂ z]
      have hzL_fn : (fun a : Fin q₁ => z (inLeft a)) = fun _ => 0 + (q₂ : ℝ) := by
        funext a; rw [hzL a, zero_add]
      have hzR_fn : (fun b : Fin q₂ => z (inRight b)) = fun _ => 0 + (-(q₁ : ℝ)) := by
        funext b; rw [hzR b, zero_add]
      rw [hzL_fn, hzR_fn]
      rw [regular_quadForm_shift P₁ (((q₁ : ℝ) - 1) / 2) hP₁.reg (fun _ => 0) (by simp) (q₂ : ℝ)]
      rw [regular_quadForm_shift P₂ (((q₂ : ℝ) - 1) / 2) hP₂.reg (fun _ => 0) (by simp) (-(q₁ : ℝ))]
      have hq0₁ : quadForm (adjMat P₁) (fun _ => 0) = 0 := by unfold quadForm; simp
      have hq0₂ : quadForm (adjMat P₂) (fun _ => 0) = 0 := by unfold quadForm; simp
      rw [hq0₁, hq0₂]
      simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
      rw [hn_eq]; ring
    refine ⟨hz_orth, ?_⟩
    rw [hz_quad, hz_norm]
    have hden : (n : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) ≠ 0 := by positivity
    exact mul_div_cancel_right₀ _ hden
  -- Part 4: Exact degrees and strict non-regularity Δ - δ = (q₂ - q₁)/2
  have hdegL : ∀ a : Fin q₁, (degIn G Finset.univ (inLeft a) : ℝ) = ((q₁ : ℝ) - 1) / 2 + (q₂ : ℝ) := by
    intro a
    rw [degIn_cast_eq_sum_adjMat, sum_fin_add_split]
    have h1 : ∑ a' : Fin q₁, adjMat G (inLeft a) (inLeft a') = ((q₁ : ℝ) - 1) / 2 := by
      rw [← hP₁.reg a, degIn_cast_eq_sum_adjMat]
      refine Finset.sum_congr rfl (fun a' _ => ?_)
      simp [G, adjMat, graphJoin, inLeft, a.isLt, a'.isLt]
    have h2 : ∑ b : Fin q₂, adjMat G (inLeft a) (inRight b) = (q₂ : ℝ) := by
      have ht : ∀ b : Fin q₂, adjMat G (inLeft a) (inRight b) = 1 := fun b => by
        have hb : ¬ (q₁ + b.val) < q₁ := by omega
        simp [G, adjMat, graphJoin, inLeft, inRight, a.isLt, hb]
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [h1, h2]
  have hdegR : ∀ b : Fin q₂, (degIn G Finset.univ (inRight b) : ℝ) = ((q₂ : ℝ) - 1) / 2 + (q₁ : ℝ) := by
    intro b
    rw [degIn_cast_eq_sum_adjMat, sum_fin_add_split]
    have hb : ¬ (q₁ + b.val) < q₁ := by omega
    have h1 : ∑ a : Fin q₁, adjMat G (inRight b) (inLeft a) = (q₁ : ℝ) := by
      have ht : ∀ a : Fin q₁, adjMat G (inRight b) (inLeft a) = 1 := fun a => by
        simp [G, adjMat, graphJoin, inLeft, inRight, a.isLt, hb]
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2 : ∑ b' : Fin q₂, adjMat G (inRight b) (inRight b') = ((q₂ : ℝ) - 1) / 2 := by
      rw [← hP₂.reg b, degIn_cast_eq_sum_adjMat]
      refine Finset.sum_congr rfl (fun b' _ => ?_)
      have hb' : ¬ (q₁ + b'.val) < q₁ := by omega
      have hadj : G.Adj (inRight b) (inRight b') ↔ P₂.Adj b b' := by
        simp only [G, graphJoin, inRight, Fin.val_natAdd, dif_neg hb, dif_neg hb']
        have hf1 : (⟨q₁ + b.val - q₁, by omega⟩ : Fin q₂) = b := Fin.ext (by dsimp; omega)
        have hf2 : (⟨q₁ + b'.val - q₁, by omega⟩ : Fin q₂) = b' := Fin.ext (by dsimp; omega)
        rw [hf1, hf2]
      simp only [adjMat, hadj]
    rw [h1, h2]; ring
  have hgap : (((q₁ : ℝ) - 1) / 2 + (q₂ : ℝ)) - (((q₂ : ℝ) - 1) / 2 + (q₁ : ℝ)) =
      ((q₂ : ℝ) - (q₁ : ℝ)) / 2 := by ring
  -- Part 5: Exact density d(G) = 1/2 + q₁q₂/(n(n-1)) and cut discrepancy > (1/5) q₁ q₂
  have hdG_eq : combDensity G Finset.univ = 1 / 2 + (q₁ : ℝ) * (q₂ : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hde : (doubleEdgeCount G Finset.univ : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) / 2 + (q₁ : ℝ) * (q₂ : ℝ) := by
      unfold doubleEdgeCount
      rw [Nat.cast_sum, sum_fin_add_split]
      simp_rw [hdegL, hdegR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_eq]
      ring
    unfold combDensity
    rw [Finset.card_univ, Fintype.card_fin, hde]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have hn11 : 11 ≤ n := by omega
      have : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
      linarith
    change ((n : ℝ) * ((n : ℝ) - 1) / 2 + (q₁ : ℝ) * (q₂ : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) =
      1 / 2 + (q₁ : ℝ) * (q₂ : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
    field_simp [hn_pos.ne', hn1_ne]
  have hcut_eq : (q₁ : ℝ) * (q₂ : ℝ) - combDensity G Finset.univ * ((q₁ : ℝ) * (q₂ : ℝ)) =
      (q₁ : ℝ) * (q₂ : ℝ) * (1 / 2 - (q₁ : ℝ) * (q₂ : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [hdG_eq]; ring
  have hcut_lb : ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1)) * ((q₁ : ℝ) * (q₂ : ℝ)) ≤
      (q₁ : ℝ) * (q₂ : ℝ) - combDensity G Finset.univ * ((q₁ : ℝ) * (q₂ : ℝ)) := by
    rw [hcut_eq]
    have h4q : 4 * ((q₁ : ℝ) * (q₂ : ℝ)) ≤ (n : ℝ) ^ 2 := by
      rw [hn_eq]; nlinarith [sq_nonneg ((q₁ : ℝ) - (q₂ : ℝ))]
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have hn11 : 11 ≤ n := by omega
      have : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
      linarith
    have hfrac : (q₁ : ℝ) * (q₂ : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ (n : ℝ) / (4 * ((n : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (mul_pos hn_pos hn1_pos) (by positivity)]
      nlinarith
    have hdiff : ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1)) ≤
        1 / 2 - (q₁ : ℝ) * (q₂ : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hid : 1 / 2 - (n : ℝ) / (4 * ((n : ℝ) - 1)) = ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1)) := by
        field_simp [hn1_pos.ne']; ring
      linarith
    have hprod_pos : 0 < (q₁ : ℝ) * (q₂ : ℝ) := mul_pos hq1_pos hq2_pos
    nlinarith
  have hcut_fifth : (1 / 5 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) <
      (q₁ : ℝ) * (q₂ : ℝ) - combDensity G Finset.univ * ((q₁ : ℝ) * (q₂ : ℝ)) := by
    have hn11 : (11 : ℝ) ≤ (n : ℝ) := by
      have : 11 ≤ n := by omega
      exact_mod_cast this
    have h15 : (1 / 5 : ℝ) < ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hprod_pos : 0 < (q₁ : ℝ) * (q₂ : ℝ) := mul_pos hq1_pos hq2_pos
    nlinarith
  exact ⟨hcap_max, hlt_half_sqrtn, hmin_lb, hz_prop, ⟨hdegL, hdegR, hgap⟩,
         ⟨hcut_eq, hcut_lb, hcut_fifth⟩⟩

end PaleyJoinConstruction

end SpectralAKS
