import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions and Locked Constants for One-Sided Spectral AKS

This module defines:
- Finite simple-graph induced degree, edge count, combinatorial density `d(G[U])`,
  quadratic density `ρ(G[U])`, near-regularity, and Mathlib `SimpleGraph.induce` bridges.
- Quadratic form `quadForm`, one-sided `1⊥`-spectral bound `OneSidedSpectralBound`,
  centered spectral cap `CenteredSpectralCap`, and fractional quadratic density cap.
- All locked analytic constants from `AUDIT_SPRINT1_F3.md` §3 (`C_sp`, `m0`, `n0`,
  `a_prime`, `n1`).
-/

open Finset BigOperators

namespace SpectralAKS

section GraphDefs

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Adjacency matrix entry `A_{ij} ∈ {0, 1}` of `G` over `ℝ`. -/
def adjMat (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else 0

lemma adjMat_symm (i j : Fin n) : adjMat G i j = adjMat G j i := by
  simp only [adjMat, G.adj_comm]

lemma adjMat_diag (i : Fin n) : adjMat G i i = 0 := by
  simp only [adjMat, G.loopless.irrefl i, ↓reduceIte]

lemma adjMat_nonneg (i j : Fin n) : 0 ≤ adjMat G i j := by
  unfold adjMat; split_ifs <;> norm_num

lemma adjMat_le_one (i j : Fin n) : adjMat G i j ≤ 1 := by
  unfold adjMat; split_ifs <;> norm_num

/-- Degree of vertex `v` inside the induced subgraph `G[U]`. -/
def degIn (U : Finset (Fin n)) (v : Fin n) : ℕ :=
  (U.filter (fun u => G.Adj v u)).card

/-- Twice the number of edges in `G[U]`, i.e., `∑ v ∈ U, deg_{G[U]}(v)`. -/
def doubleEdgeCount (U : Finset (Fin n)) : ℕ :=
  ∑ v ∈ U, degIn G U v

/-- Number of edges in `G[U]`. -/
def edgeCount (U : Finset (Fin n)) : ℕ :=
  (G.induce (U : Set (Fin n))).edgeFinset.card

/-- Bridge: `degIn G U v` equals Mathlib's `SimpleGraph.degree` on `G.induce U`. -/
lemma degIn_eq_induce_degree (U : Finset (Fin n)) (v : Fin n) (hv : v ∈ U) :
    degIn G U v = (G.induce (U : Set (Fin n))).degree ⟨v, hv⟩ := by
  classical
  rw [SimpleGraph.degree, degIn]
  refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset]
    exact (Finset.mem_filter.mp hu).2
  · intro u₁ _ u₂ _ h
    exact congrArg Subtype.val h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw⟩, rfl⟩

/-- Bridge: `doubleEdgeCount G U = 2 * edgeCount G U`. -/
lemma doubleEdgeCount_eq_two_mul_edgeCount (U : Finset (Fin n)) :
    doubleEdgeCount G U = 2 * edgeCount G U := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (U : Set (Fin n)))
  rw [edgeCount, ← hsum, doubleEdgeCount]
  rw [← Finset.sum_coe_sort U (fun v => degIn G U v)]
  refine Finset.sum_congr rfl ?_
  intro v _
  exact degIn_eq_induce_degree G U v.1 v.2

/-- Casting `degIn` to a real sum of `adjMat`. -/
lemma degIn_cast_eq_sum_adjMat (U : Finset (Fin n)) (v : Fin n) :
    (degIn G U v : ℝ) = ∑ u ∈ U, adjMat G v u := by
  simp only [degIn, adjMat, Finset.sum_boole]

/-- Casting `doubleEdgeCount` to the double real sum of `adjMat`. -/
lemma doubleEdgeCount_cast_eq_sum_adjMat (U : Finset (Fin n)) :
    (doubleEdgeCount G U : ℝ) = ∑ v ∈ U, ∑ u ∈ U, adjMat G v u := by
  simp only [doubleEdgeCount, Nat.cast_sum, degIn_cast_eq_sum_adjMat]

/-- Upper bound `degIn G U v ≤ |U| - 1` for `v ∈ U`. -/
lemma degIn_le_card_sub_one (U : Finset (Fin n)) (v : Fin n) (hv : v ∈ U) :
    degIn G U v ≤ U.card - 1 := by
  have hsub : U.filter (fun u => G.Adj v u) ⊆ U.erase v := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huU, hadj⟩
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, huU⟩
  calc degIn G U v ≤ (U.erase v).card := Finset.card_le_card hsub
    _ = U.card - 1 := Finset.card_erase_of_mem hv

/-- Upper bound `doubleEdgeCount G U ≤ |U| * (|U| - 1)`. -/
lemma doubleEdgeCount_le_mul_sub_one (U : Finset (Fin n)) :
    doubleEdgeCount G U ≤ U.card * (U.card - 1) := by
  calc doubleEdgeCount G U = ∑ v ∈ U, degIn G U v := rfl
    _ ≤ ∑ _v ∈ U, (U.card - 1) := Finset.sum_le_sum (fun v hv => degIn_le_card_sub_one G U v hv)
    _ = U.card * (U.card - 1) := by simp

/-- Monotonicity of `degIn` under subset inclusion. -/
lemma degIn_mono {S U : Finset (Fin n)} (hSU : S ⊆ U) (v : Fin n) :
    degIn G S v ≤ degIn G U v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hSU)

/-- Combinatorial density `d(G[U]) = 2 e_G(U) / (|U| (|U| - 1))`. -/
noncomputable def combDensity (U : Finset (Fin n)) : ℝ :=
  (doubleEdgeCount G U : ℝ) / ((U.card : ℝ) * ((U.card : ℝ) - 1))

/-- Quadratic density `ρ(G[U]) = 2 e_G(U) / |U|^2`. -/
noncomputable def quadDensity (U : Finset (Fin n)) : ℝ :=
  (doubleEdgeCount G U : ℝ) / ((U.card : ℝ) ^ 2)

lemma combDensity_nonneg (U : Finset (Fin n)) (hU : 2 ≤ U.card) :
    0 ≤ combDensity G U := by
  unfold combDensity
  have h1 : (0 : ℝ) < (U.card : ℝ) := by positivity
  have h2 : (0 : ℝ) < (U.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU
    linarith
  exact div_nonneg (Nat.cast_nonneg _) (mul_pos h1 h2).le

lemma combDensity_le_one (U : Finset (Fin n)) (hU : 2 ≤ U.card) :
    combDensity G U ≤ 1 := by
  unfold combDensity
  have h1 : (0 : ℝ) < (U.card : ℝ) := by positivity
  have h2 : (0 : ℝ) < (U.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU
    linarith
  rw [div_le_one (mul_pos h1 h2)]
  have hle := doubleEdgeCount_le_mul_sub_one G U
  have hcast : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  calc (doubleEdgeCount G U : ℝ) ≤ ((U.card * (U.card - 1) : ℕ) : ℝ) := by exact_mod_cast hle
    _ = (U.card : ℝ) * ((U.card : ℝ) - 1) := by rw [Nat.cast_mul, hcast]

lemma quadDensity_eq_combDensity (U : Finset (Fin n)) (hU : 2 ≤ U.card) :
    quadDensity G U = (1 - 1 / (U.card : ℝ)) * combDensity G U := by
  unfold quadDensity combDensity
  have hm : (U.card : ℝ) ≠ 0 := by positivity
  have hm1 : (U.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU
    linarith
  field_simp

lemma doubleEdgeCount_pos_of_combDensity_pos (U : Finset (Fin n))
    (hp : 0 < combDensity G U) : 2 ≤ doubleEdgeCount G U := by
  have hne : doubleEdgeCount G U ≠ 0 := by
    intro h0
    simp [combDensity, h0] at hp
  rw [doubleEdgeCount_eq_two_mul_edgeCount] at hne ⊢
  omega

/-- Induced subgraph `G[U]` is `c`-nearly regular: `deg(u) ≤ c * deg(v)` for all `u, v ∈ U`. -/
def IsNearlyRegular (U : Finset (Fin n)) (c : ℝ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, (degIn G U u : ℝ) ≤ c * (degIn G U v : ℝ)

/-- Induced subgraph `G[U]` has minimum degree at least `1`. -/
def HasPosMinDeg (U : Finset (Fin n)) : Prop :=
  ∀ v ∈ U, 1 ≤ degIn G U v

/-- `I` is an independent set in `G`. -/
def IsIndepSet (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- Any independent set is trivially `c`-nearly regular for every `c ≥ 0`. -/
lemma isNearlyRegular_of_isIndepSet (I : Finset (Fin n)) (c : ℝ) (hI : IsIndepSet G I) :
    IsNearlyRegular G I c := by
  intro u hu v hv
  have hdeg0 : ∀ w ∈ I, degIn G I w = 0 := by
    intro w hw
    rw [degIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    exact hI w hw x hx
  simp [hdeg0 u hu, hdeg0 v hv]

/-- Canonical order embedding `Fin U.card ↪ Fin n` whose range is `U`. -/
def embedFin (U : Finset (Fin n)) : Fin U.card ↪ Fin n :=
  (U.orderEmbOfFin rfl).toEmbedding

lemma embedFin_mem (U : Finset (Fin n)) (i : Fin U.card) : embedFin U i ∈ U :=
  Finset.orderEmbOfFin_mem U rfl i

/-- Canonical reindexing of an induced subgraph `G[U]` onto `Fin U.card`. -/
def inducedFinGraph (U : Finset (Fin n)) : SimpleGraph (Fin U.card) where
  Adj i j := G.Adj (embedFin U i) (embedFin U j)
  symm := ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
  loopless := ⟨fun i => G.loopless.irrefl (embedFin U i)⟩

instance inducedFinGraphDecidable (U : Finset (Fin n)) :
    DecidableRel (inducedFinGraph G U).Adj :=
  fun _ _ => inferInstanceAs (Decidable (G.Adj _ _))

/-- Pullback of a vertex subset `R ⊆ Fin U.card` back to `Finset (Fin n)`. -/
def liftSubset (U : Finset (Fin n)) (R : Finset (Fin U.card)) : Finset (Fin n) :=
  R.map (embedFin U)

lemma liftSubset_subset (U : Finset (Fin n)) (R : Finset (Fin U.card)) :
    liftSubset U R ⊆ U := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
  exact embedFin_mem U i

lemma liftSubset_card (U : Finset (Fin n)) (R : Finset (Fin U.card)) :
    (liftSubset U R).card = R.card :=
  Finset.card_map _

lemma embedFin_surj (U : Finset (Fin n)) {x : Fin n} (hx : x ∈ U) :
    ∃ i : Fin U.card, embedFin U i = x := by
  refine ⟨(U.orderIsoOfFin rfl).symm ⟨x, hx⟩, ?_⟩
  change ((U.orderIsoOfFin rfl) ((U.orderIsoOfFin rfl).symm ⟨x, hx⟩)).1 = x
  simp

lemma degIn_liftSubset (U : Finset (Fin n)) (R : Finset (Fin U.card)) (i : Fin U.card) :
    degIn G (liftSubset U R) (embedFin U i) =
      degIn (inducedFinGraph G U) R i := by
  classical
  unfold degIn liftSubset
  refine (Finset.card_bij (fun j _ => embedFin U j) ?_ ?_ ?_).symm
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjR, hadj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨j, hjR, rfl⟩, hadj⟩
  · intro j₁ _ j₂ _ h
    exact (embedFin U).injective h
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxR, hadj⟩
    rcases Finset.mem_map.mp hxR with ⟨j, hjR, rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hjR, hadj⟩, rfl⟩

lemma isNearlyRegular_liftSubset (U : Finset (Fin n)) (R : Finset (Fin U.card)) (c : ℝ)
    (hreg : IsNearlyRegular (inducedFinGraph G U) R c) :
    IsNearlyRegular G (liftSubset U R) c := by
  intro u hu v hv
  rcases Finset.mem_map.mp hu with ⟨i, hiR, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨j, hjR, rfl⟩
  rw [degIn_liftSubset G U R i, degIn_liftSubset G U R j]
  exact hreg i hiR j hjR

lemma hasPosMinDeg_liftSubset (U : Finset (Fin n)) (R : Finset (Fin U.card))
    (hpos : HasPosMinDeg (inducedFinGraph G U) R) :
    HasPosMinDeg G (liftSubset U R) := by
  intro v hv
  rcases Finset.mem_map.mp hv with ⟨i, hiR, rfl⟩
  rw [degIn_liftSubset G U R i]
  exact hpos i hiR

lemma liftSubset_univ (U : Finset (Fin n)) : liftSubset U Finset.univ = U := by
  ext x
  constructor
  · exact fun hx => liftSubset_subset U Finset.univ hx
  · intro hx
    rcases embedFin_surj U hx with ⟨i, rfl⟩
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

lemma doubleEdgeCount_inducedFinGraph (U : Finset (Fin n)) :
    doubleEdgeCount (inducedFinGraph G U) Finset.univ = doubleEdgeCount G U := by
  calc doubleEdgeCount (inducedFinGraph G U) Finset.univ
      = ∑ i : Fin U.card, degIn (inducedFinGraph G U) Finset.univ i := rfl
    _ = ∑ i : Fin U.card, degIn G (liftSubset U Finset.univ) (embedFin U i) :=
        Finset.sum_congr rfl (fun i _ => (degIn_liftSubset G U Finset.univ i).symm)
    _ = ∑ x ∈ liftSubset U Finset.univ, degIn G (liftSubset U Finset.univ) x := by
        unfold liftSubset; rw [Finset.sum_map]
    _ = doubleEdgeCount G U := by rw [liftSubset_univ U]; rfl

lemma combDensity_inducedFinGraph (U : Finset (Fin n)) :
    combDensity (inducedFinGraph G U) Finset.univ = combDensity G U := by
  simp only [combDensity, doubleEdgeCount_inducedFinGraph, Finset.card_univ, Fintype.card_fin]

lemma quadDensity_inducedFinGraph (U : Finset (Fin n)) :
    quadDensity (inducedFinGraph G U) Finset.univ = quadDensity G U := by
  simp only [quadDensity, doubleEdgeCount_inducedFinGraph, Finset.card_univ, Fintype.card_fin]

end GraphDefs

section SpectralAndFractionalDefs

/-- Quadratic form `xᵀ A x = ∑ i, ∑ j, x i * A i j * x j`. -/
def quadForm {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j

/-- Matrix-vector product `(A x)_i = ∑ j, A i j * x j`. -/
def matVec {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, A i j * x j

lemma quadForm_eq_sum_matVec {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    quadForm A x = ∑ i : Fin n, x i * matVec A x i := by
  unfold quadForm matVec
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

/-- Symmetry predicate for a real matrix `A : Fin n → Fin n → ℝ`. -/
def IsSymmMat {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, A i j = A j i

/-- One-sided `1⊥` quadratic-form upper bound: `λ_max^⊥(A) ≤ Λ`. -/
def OneSidedSpectralBound {n : ℕ} (A : Fin n → Fin n → ℝ) (Λ : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∑ i : Fin n, x i) = 0 → quadForm A x ≤ Λ * ∑ i : Fin n, (x i) ^ 2

/-- Centered one-sided spectral cap `λ_max(P A P) ≤ Λ` (equivalently `0 ≤ Λ` and `λ_max^⊥(A) ≤ Λ`). -/
def CenteredSpectralCap {n : ℕ} (A : Fin n → Fin n → ℝ) (Λ : ℝ) : Prop :=
  0 ≤ Λ ∧ OneSidedSpectralBound A Λ

/-- Fractional quadratic density cap: for every `w ∈ [0,1]^m` with average `u ≥ γ_cap`,
    `wᵀ A w / (∑ w_i)^2 ≤ cap`. -/
def HasFractionalCap {m : ℕ} (A : Fin m → Fin m → ℝ) (γ_cap cap : ℝ) : Prop :=
  ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → γ_cap * (m : ℝ) ≤ (∑ i : Fin m, w i) →
    quadForm A w ≤ cap * (∑ i : Fin m, w i) ^ 2

end SpectralAndFractionalDefs

/-- Cauchy-Schwarz inequality for finite sums: `(∑_{i ∈ s} f i)^2 ≤ |s| * ∑_{i ∈ s} (f i)^2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hterm : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ j ∈ s, 2 * f i * f j = 2 * f i * ∑ j ∈ s, f j := by
        rw [Finset.mul_sum]
      rw [hmid]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcross : ∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [hcross]; ring
  linarith

section LockedConstants

/-- Locked dense exponent `C_sp(ε) = ln(12√2 / √ε) / ln(1 + (3/128)ε)` (`AUDIT_SPRINT1_F3.md` §3). -/
noncomputable def C_sp (ε : ℝ) : ℝ :=
  Real.log (12 * Real.sqrt 2 / Real.sqrt ε) / Real.log (1 + 3 / 128 * ε)

/-- Locked `lem:qp-bern` threshold `m_0(ε) = (864/ε) ln(175/ε)`. -/
noncomputable def m0 (ε : ℝ) : ℝ :=
  864 / ε * Real.log (175 / ε)

/-- Locked dense threshold `n_0(p, ε, β)` when `λ_max(PAP) ≤ n^(1-β)`. -/
noncomputable def n0 (p ε β : ℝ) : ℝ :=
  max ((680 / (ε ^ ((3 : ℝ) / 2) * p ^ C_sp ε)) ^ (1 / β))
      (13040 / (ε ^ ((5 : ℝ) / 2) * p ^ C_sp ε) *
        Real.log (39120 / (ε ^ ((5 : ℝ) / 2) * p ^ C_sp ε)))

/-- Locked sparse dichotomy exponent `a'(ε, β) = 2β / (3 C_sp(ε))`. -/
noncomputable def a_prime (ε β : ℝ) : ℝ :=
  2 * β / (3 * C_sp ε)

/-- Locked sparse threshold `n_1(ε, β)`. -/
noncomputable def n1 (ε β : ℝ) : ℝ :=
  (52160 / (β * ε ^ ((5 : ℝ) / 2)) *
    Real.log (156480 / (β * ε ^ ((5 : ℝ) / 2)))) ^ (4 / β)

end LockedConstants

end SpectralAKS
