import SpectralAKS.Interlacing
import SpectralAKS.Peeling
import SpectralAKS.BernoulliBridges
import SpectralAKS.DensityIncrement

/-!
# Step 3 (Assembly): Full Unconditional Proof of Theorem 1 (Dense, Zero-Increment, & Sparse)

Assembles Steps 1–3 into the complete, **100% unconditional** Lean 4 formalization of
**Theorem 1** from `PROOFS_SPECTRAL_AKS.md` and `AUDIT_SPRINT1_F3.md` §3 (with both
probabilistic bridges P1 and P2 formally proved via finite product weights in
`BernoulliBridges.lean`, zero `sorry`, and zero custom axioms):
- `theorem1a_dense_nonasymptotic`: Theorem 1(a) (non-asymptotic dense / fixed-`p` regime)
- `theorem1a_dense_n0`: Theorem 1(a) under `λ_max(PAP) ≤ n^(1-β)` and `n ≥ n_0(p, ε, β)`
- `theorem1a_zero_increment`: Theorem 1(a) Zero-Increment (`k = 0`) Refinement
- `theorem1b_spectral_dichotomy`: Theorem 1(b) Spectral Dichotomy (arbitrary density)
- `theorem1b_unconditional_bound` & `theorem1b_beta_half`: Unconditional `f(G, 1+ε)` bounds
-/

open Finset BigOperators

namespace SpectralAKS

section CoreExtraction

/-- Shared Steps 2–5 extraction pipeline (`Lemma 3.2 → Theorem 2.2 → Lemma 3.3`):
given a graph `G'` on `m ≤ n` vertices with `CenteredSpectralCap (adjMat G') Λ`,
`m ≥ m_0(ε)`, positive density `p' = d(G') > 0`, discrete cap (3.1), spectral threshold
`Λ ≤ (1/340) ε^(3/2) ((m - 1) p')`, and rounding floor
`(3260 / ε^(5/2)) ln(2 n + 1) ≤ (m - 1) p'`, extracts `R ⊆ Fin m` that is
`(1 + ε)`-nearly regular with `δ(G'[R]) ≥ 1` and `|R| > (1/10) √ε m`. -/
theorem core_extract_from_discrete_cap {m n : ℕ} (hmn : m ≤ n)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {ε Λ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G') Λ)
    (hm_ge : m0 ε ≤ (m : ℝ))
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hdisc : ∀ S : Finset (Fin m),
      (1 / (12 * Real.sqrt 2) * Real.sqrt ε) * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + 3 / 128 * ε) * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)))
    (hΛ : Λ ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (((m : ℝ) - 1) * combDensity G' Finset.univ))
    (hround : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      ((m : ℝ) - 1) * combDensity G' Finset.univ) :
    ∃ R : Finset (Fin m),
      IsNearlyRegular G' R (1 + ε) ∧
      HasPosMinDeg G' R ∧
      (1 / 10 : ℝ) * Real.sqrt ε * (m : ℝ) < (R.card : ℝ) := by
  -- Ensure m ≥ 2 from m ≥ m_0(ε) > 2 / γ_0 > 2
  have hm_ge2 : 2 ≤ m := by
    have h1 := lt_of_lt_of_le (m0_gt_two_div_gamma0 hε0 hε1) hm_ge
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqε : Real.sqrt ε ≤ 1 := by
      calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
        _ = 1 := Real.sqrt_one
    have hgt : (2 : ℝ) < (m : ℝ) := by
      have : 2 < 2 / (1 / (12 * Real.sqrt 2) * Real.sqrt ε) := by
        rw [lt_div_iff₀ (by positivity)]
        have : 1 / (12 * Real.sqrt 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith [Real.sqrt_pos.mpr hε0]
      linarith
    exact_mod_cast hgt.le
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    linarith
  set p' : ℝ := combDensity G' Finset.univ
  set ρ' : ℝ := quadDensity G' Finset.univ
  have hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, adjMat G' i j) / ((m : ℝ) ^ 2) := by
    dsimp [ρ', quadDensity]
    rw [Fintype.card_fin, doubleEdgeCount_cast_eq_sum_adjMat]
  have hmρ'_eq : (m : ℝ) * ρ' = ((m : ℝ) - 1) * p' := by
    dsimp [ρ', p']
    have h := quadDensity_eq_combDensity G' Finset.univ (by simpa using hm_ge2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [h]; field_simp
  have hρ'_pos : 0 < ρ' := by
    have : 0 < (m : ℝ) * ρ' := by rw [hmρ'_eq]; exact mul_pos hm1_pos hp'_pos
    nlinarith
  -- Step 2: Fractional cap via Lemma 3.2 (Bridge P1)
  have hcap := lemma3_2_bernoulli_cap G' hε0 hε1 hm_ge hp'_pos hdisc
  -- Step 3: Check κ ≤ (1/120) * (ε/2) * √(ε/2) from Λ ≤ (1/340) ε^(3/2) ((m-1) p')
  set ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  have hε'_le : ε' ≤ 1 / 2 := by dsimp [ε']; linarith
  have hκ_shift : Λ / ((m : ℝ) * ρ') ≤ (1 / 120) * (ε' * Real.sqrt ε') := by
    rw [hmρ'_eq, div_le_iff₀ (mul_pos hm1_pos hp'_pos)]
    have hsq2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hε32_eq : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 / 2) by norm_num, Real.rpow_add hε0,
          Real.rpow_one, Real.sqrt_eq_rpow]
    have hε'_32 : ε' * Real.sqrt ε' = ε * Real.sqrt ε / (2 * Real.sqrt 2) := by
      dsimp [ε']
      rw [Real.sqrt_div hε0.le]
      field_simp
    rw [hε'_32]
    have hcoeff : (1 / 340 : ℝ) < (1 / 120) / (2 * Real.sqrt 2) := by
      rw [show (1 / 120 : ℝ) / (2 * Real.sqrt 2) = 1 / (240 * Real.sqrt 2) by ring]
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hfac : 0 < ε * Real.sqrt ε * (((m : ℝ) - 1) * p') := by positivity
    have h1 : (1 / 340 : ℝ) * (ε * Real.sqrt ε * (((m : ℝ) - 1) * p')) <
        ((1 / 120) / (2 * Real.sqrt 2)) * (ε * Real.sqrt ε * (((m : ℝ) - 1) * p')) :=
      mul_lt_mul_of_pos_right hcoeff hfac
    have hassoc : (1 / 120 : ℝ) * (ε * Real.sqrt ε / (2 * Real.sqrt 2)) * (((m : ℝ) - 1) * p') =
        ((1 / 120) / (2 * Real.sqrt 2)) * (ε * Real.sqrt ε * (((m : ℝ) - 1) * p')) := by ring
    rw [hε32_eq] at hΛ
    linarith
  -- Step 4: Shifted B1c-SI + Shift Removal via Theorem 2.2
  have hεt_le : ε / 32 ≤ ε' / 16 := by dsimp [ε']; linarith
  rcases theorem2_2_shift_removal hm_ge2 (adjMat G') (adjMat_symm G') (adjMat_nonneg G')
      (adjMat_le_one G') Λ ε' (ε / 32) hspec.1 hspec.2 hε'_pos hε'_le (by positivity) hεt_le
      ρ' hρ'_def hρ'_pos hcap hκ_shift with
    ⟨w, d_min, hw_box, hw_sum, _, hd_half, hd_le_αm, hreg_w⟩
  have hα_eq : (1 / 6 : ℝ) * Real.sqrt ε' = 1 / (6 * Real.sqrt 2) * Real.sqrt ε := by
    dsimp [ε']; rw [Real.sqrt_div hε0.le]; field_simp
  have hw_sum' : ∑ i : Fin m, w i = 1 / (6 * Real.sqrt 2) * Real.sqrt ε * (m : ℝ) := by
    rw [hw_sum, hα_eq]
  have hd_pos : 0 < d_min := lt_trans (by positivity) hd_half
  have hd_le_W : d_min ≤ ∑ i : Fin m, w i := by rw [hw_sum]; exact hd_le_αm
  have hreg_w' : ∀ v : Fin m, 0 < w v →
      d_min ≤ matVec (adjMat G') w v ∧ matVec (adjMat G') w v ≤ (1 + 11 / 20 * ε) * d_min := by
    intro v hv
    have h := hreg_w v hv
    have h11 : 1 + (11 / 10 : ℝ) * ε' = 1 + 11 / 20 * ε := by dsimp [ε']; ring
    rwa [h11] at h
  -- Step 5: Verify Chernoff rounding concentration floor (3.2) and apply Lemma 3.3 (Bridge P2)
  have hconc : Real.log (2 * (n : ℝ) + 1) < ε ^ 2 / 192 * d_min := by
    have hsq2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hd_lb : 1 / (12 * Real.sqrt 2) * Real.sqrt ε * (((m : ℝ) - 1) * p') < d_min := by
      have : (1 / 2 : ℝ) * ((1 / 6) * Real.sqrt ε') * ρ' * (m : ℝ) =
          1 / (12 * Real.sqrt 2) * Real.sqrt ε * (((m : ℝ) - 1) * p') := by
        rw [hα_eq, ← hmρ'_eq]; ring
      linarith
    have hε52_eq : ε ^ ((5 : ℝ) / 2) = ε ^ 2 * Real.sqrt ε := by
      rw [show ((5 : ℝ) / 2) = 2 + (1 / 2) by norm_num, Real.rpow_add hε0,
          Real.rpow_two, Real.sqrt_eq_rpow]
    have h1 : ε ^ ((5 : ℝ) / 2) / (2304 * Real.sqrt 2) * (((m : ℝ) - 1) * p') <
        ε ^ 2 / 192 * d_min := by
      have hmul := mul_lt_mul_of_pos_left hd_lb (by positivity : 0 < ε ^ 2 / 192)
      have hlhs : ε ^ 2 / 192 * (1 / (12 * Real.sqrt 2) * Real.sqrt ε * (((m : ℝ) - 1) * p')) =
          ε ^ ((5 : ℝ) / 2) / (2304 * Real.sqrt 2) * (((m : ℝ) - 1) * p') := by
        rw [hε52_eq]; ring
      linarith
    have h2 : ε ^ ((5 : ℝ) / 2) / 3260 * (((m : ℝ) - 1) * p') <
        ε ^ ((5 : ℝ) / 2) / (2304 * Real.sqrt 2) * (((m : ℝ) - 1) * p') := by
      have hcoeff : (1 / 3260 : ℝ) < 1 / (2304 * Real.sqrt 2) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hfac : 0 < ε ^ ((5 : ℝ) / 2) * (((m : ℝ) - 1) * p') := by
        have : 0 < ε ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
        positivity
      have hlhs : ε ^ ((5 : ℝ) / 2) / 3260 * (((m : ℝ) - 1) * p') =
          (1 / 3260 : ℝ) * (ε ^ ((5 : ℝ) / 2) * (((m : ℝ) - 1) * p')) := by ring
      have hrhs : ε ^ ((5 : ℝ) / 2) / (2304 * Real.sqrt 2) * (((m : ℝ) - 1) * p') =
          (1 / (2304 * Real.sqrt 2)) * (ε ^ ((5 : ℝ) / 2) * (((m : ℝ) - 1) * p')) := by ring
      rw [hlhs, hrhs]; exact mul_lt_mul_of_pos_right hcoeff hfac
    have h3 : Real.log (2 * (n : ℝ) + 1) ≤ ε ^ ((5 : ℝ) / 2) / 3260 * (((m : ℝ) - 1) * p') := by
      have hε52_pos : 0 < ε ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
      have hmul := mul_le_mul_of_nonneg_left hround (by positivity : 0 ≤ ε ^ ((5 : ℝ) / 2) / 3260)
      have hlhs : ε ^ ((5 : ℝ) / 2) / 3260 *
          (3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1)) =
          Real.log (2 * (n : ℝ) + 1) := by field_simp
      linarith
    linarith
  exact lemma3_3_bernoulli_rounding hmn G' hε0 hε1 w hw_box hw_sum' d_min hd_pos hd_le_W
    hreg_w' hconc

end CoreExtraction

section Theorem1Assembly

/-- **Theorem 1(a) (Dense / Fixed-`p` Non-Asymptotic — 100% Unconditional).**
Matches `AUDIT_SPRINT1_F3.md` §3.2(1) and `PROOFS_SPECTRAL_AKS.md` Theorem 1(a) verbatim. -/
theorem theorem1a_dense_nonasymptotic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {ε p Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p)
    (hspec : CenteredSpectralCap (adjMat G) Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm0 : m0 ε ≤ p ^ C_sp ε * (n : ℝ))
    (hΛ : Λ ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (p ^ C_sp ε * (n : ℝ) - 1))
    (hround : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      p ^ C_sp ε * (n : ℝ) - 1) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      (1 / 10 : ℝ) * Real.sqrt ε * p ^ C_sp ε * (n : ℝ) < (R.card : ℝ) ∧
      (1 / 10 : ℝ) * Real.sqrt ε * p ^ (44 * Real.log (17 / Real.sqrt ε) / ε) * (n : ℝ) ≤
        (1 / 10 : ℝ) * Real.sqrt ε * p ^ C_sp ε * (n : ℝ) := by
  set γ_0 : ℝ := 1 / (12 * Real.sqrt 2) * Real.sqrt ε
  set ε_0 : ℝ := 3 / 128 * ε
  have hγ0_pos : 0 < γ_0 := by dsimp [γ_0]; positivity
  have hsq2 : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqε : Real.sqrt ε ≤ 1 := by
    calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
      _ = 1 := Real.sqrt_one
  have hγ0_lt : γ_0 < 1 / 16 := by
    dsimp [γ_0]
    have h1 : 1 / (12 * Real.sqrt 2) < 1 / 16 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [Real.sqrt_pos.mpr hε0]
  have hprod_lt : (1 + ε_0) * γ_0 < 1 := by
    have h1 : 1 + ε_0 ≤ 131 / 128 := by dsimp [ε_0]; linarith
    nlinarith
  have hexp_eq : Real.log (1 / γ_0) / Real.log (1 + ε_0) = C_sp ε := C_sp_eq_gamma0_eps0 hε0
  have hmlb_2g : 2 / γ_0 ≤ p ^ (Real.log (1 / γ_0) / Real.log (1 + ε_0)) * (n : ℝ) := by
    rw [hexp_eq]
    exact le_trans (m0_gt_two_div_gamma0 hε0 hε1).le hm0
  -- Step 1: Combinatorial density increment (Lemma 3.1)
  rcases lemma3_1_density_increment G hn hp0 hγ0_pos (by linarith) (by dsimp [ε_0]; positivity)
      hprod_lt hdG hmlb_2g with
    ⟨k, ch, _, _, _, _, hinv, hdiscU⟩
  let U : Finset (Fin n) := ch ⟨k, Nat.lt_succ_self k⟩
  have hU_inv := hinv ⟨k, Nat.lt_succ_self k⟩
  rw [hexp_eq] at hU_inv
  have hm_ge_mlb : p ^ C_sp ε * (n : ℝ) ≤ (U.card : ℝ) := hU_inv.2.2.1
  have hm_ge_m0 : m0 ε ≤ (U.card : ℝ) := le_trans hm0 hm_ge_mlb
  have hpU_pos : 0 < combDensity G U := lt_of_lt_of_le (by positivity) hU_inv.2.2.2.1
  have hprod_m1 : p ^ C_sp ε * (n : ℝ) - 1 ≤ ((U.card : ℝ) - 1) * combDensity G U :=
    hU_inv.2.2.2.2.2
  have hU_le_n : U.card ≤ n := by
    have := Finset.card_le_univ U; rwa [Fintype.card_fin] at this
  -- Reindex G[U] onto Fin U.card and propagate λ_max(PAP) via Lemma 1.1
  let G' := inducedFinGraph G U
  have hspec' : CenteredSpectralCap (adjMat G') Λ := lemma1_1_graph_interlacing G Λ hspec U
  have hp'_eq : combDensity G' Finset.univ = combDensity G U := combDensity_inducedFinGraph G U
  have hdisc' : ∀ S : Finset (Fin U.card),
      γ_0 * (U.card : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + ε_0) * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    intro S hS_size
    let S' := liftSubset U S
    have hS'_sub : S' ⊆ U := liftSubset_subset U S
    have hS'_card : S'.card = S.card := liftSubset_card U S
    have hde_eq : doubleEdgeCount G' S = doubleEdgeCount G S' := by
      calc doubleEdgeCount G' S = ∑ i ∈ S, degIn G' S i := rfl
        _ = ∑ i ∈ S, degIn G (liftSubset U S) (embedFin U i) :=
            Finset.sum_congr rfl (fun i _ => (degIn_liftSubset G U S i).symm)
        _ = ∑ x ∈ liftSubset U S, degIn G (liftSubset U S) x := by
            unfold liftSubset; rw [Finset.sum_map]
        _ = doubleEdgeCount G S' := rfl
    rw [hde_eq, hp'_eq, ← hS'_card]
    exact hdiscU S' hS'_sub (by rwa [hS'_card])
  have hΛ' : Λ ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (((U.card : ℝ) - 1) * combDensity G' Finset.univ) := by
    rw [hp'_eq]
    have hfac : 0 ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) := by positivity
    exact le_trans hΛ (mul_le_mul_of_nonneg_left hprod_m1 hfac)
  have hround' : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      ((U.card : ℝ) - 1) * combDensity G' Finset.univ := by
    rw [hp'_eq]; exact le_trans hround hprod_m1
  -- Steps 2-5 via core_extract_from_discrete_cap
  rcases core_extract_from_discrete_cap hU_le_n G' hε0 hε1 hspec' hm_ge_m0
      (by rwa [hp'_eq]) hdisc' hΛ' hround' with
    ⟨R', hR'_reg, hR'_pos, hR'_card⟩
  -- Lift R' back to Finset (Fin n)
  let R := liftSubset U R'
  refine ⟨R, isNearlyRegular_liftSubset G U R' (1 + ε) hR'_reg,
    hasPosMinDeg_liftSubset G U R' hR'_pos, ?_, ?_⟩
  · rw [liftSubset_card]
    have hfac : 0 < (1 / 10 : ℝ) * Real.sqrt ε := by positivity
    have h1 : (1 / 10 : ℝ) * Real.sqrt ε * p ^ C_sp ε * (n : ℝ) ≤
        (1 / 10 : ℝ) * Real.sqrt ε * (U.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm_ge_mlb hfac.le
      linarith
    linarith
  · have hp1 : p ≤ 1 := le_trans hdG (combDensity_le_one G Finset.univ (by simpa using hn))
    have hC := C_sp_bounds hε0 hε1
    have hC_lt : C_sp ε ≤ 44 * Real.log (17 / Real.sqrt ε) / ε :=
      le_trans hC.2.2.1 hC.2.2.2.le
    have hpow := Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hC_lt
    have hfac : 0 ≤ (1 / 10 : ℝ) * Real.sqrt ε * (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow hfac
    linarith

/-- **Theorem 1(a) at `n ≥ n_0(p, ε, β)` (`λ_max(PAP) ≤ n^(1-β)`).** -/
theorem theorem1a_dense_n0 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε p β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hβ0 : 0 < β)
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hdG : p ≤ combDensity G Finset.univ)
    (hn0 : n0 p ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      (1 / 10 : ℝ) * Real.sqrt ε * p ^ C_sp ε * (n : ℝ) < (R.card : ℝ) ∧
      (1 / 10 : ℝ) * Real.sqrt ε * p ^ (44 * Real.log (17 / Real.sqrt ε) / ε) * (n : ℝ) ≤
        (1 / 10 : ℝ) * Real.sqrt ε * p ^ C_sp ε * (n : ℝ) := by
  have hhyps := n0_implies_thm1a_hypotheses hp0 hp1 hε0 hε1 hβ0 hn0
  have hn2 : 2 ≤ n := by exact_mod_cast hhyps.1
  exact theorem1a_dense_nonasymptotic G hn2 hε0 hε1 hp0 hspec hdG
    hhyps.2.1 hhyps.2.2.1 hhyps.2.2.2

/-- **Theorem 1(a) — Zero-Increment (`k = 0`) Refinement (100% Unconditional).**
Matches `AUDIT_SPRINT1_F3.md` §3.2(2): when `G` already obeys the discrete one-sided cap at
`(γ_0, ε_0) = ((1/(12√2))√ε, (3/128)ε)`, skips density increment (`k = 0`) and extracts
`|R| > (1/10) √ε n` with zero `p^{C_sp(ε)}` loss! -/
theorem theorem1a_zero_increment {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε p Λ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p)
    (hspec : CenteredSpectralCap (adjMat G) Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hdisc : ∀ S : Finset (Fin n),
      (1 / (12 * Real.sqrt 2) * Real.sqrt ε) * (n : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G S : ℝ) ≤
        (1 + 3 / 128 * ε) * combDensity G Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)))
    (hm0 : m0 ε ≤ (n : ℝ))
    (hΛ : Λ ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (((n : ℝ) - 1) * p))
    (hround : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤ ((n : ℝ) - 1) * p) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      (1 / 10 : ℝ) * Real.sqrt ε * (n : ℝ) < (R.card : ℝ) := by
  have hn_ge2 : 2 ≤ n := by
    have h1 := lt_of_lt_of_le (m0_gt_two_div_gamma0 hε0 hε1) hm0
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqε : Real.sqrt ε ≤ 1 := by
      calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
        _ = 1 := Real.sqrt_one
    have hgt : (2 : ℝ) < (n : ℝ) := by
      have : 2 < 2 / (1 / (12 * Real.sqrt 2) * Real.sqrt ε) := by
        rw [lt_div_iff₀ (by positivity)]
        have : 1 / (12 * Real.sqrt 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith [Real.sqrt_pos.mpr hε0]
      linarith
    exact_mod_cast hgt.le
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    linarith
  have hprod : ((n : ℝ) - 1) * p ≤ ((n : ℝ) - 1) * combDensity G Finset.univ :=
    mul_le_mul_of_nonneg_left hdG hn1_pos.le
  have hΛ' : Λ ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (((n : ℝ) - 1) * combDensity G Finset.univ) :=
    le_trans hΛ (mul_le_mul_of_nonneg_left hprod (by positivity))
  have hround' : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      ((n : ℝ) - 1) * combDensity G Finset.univ :=
    le_trans hround hprod
  exact core_extract_from_discrete_cap (le_refl n) G hε0 hε1 hspec hm0
    (lt_of_lt_of_le hp0 hdG) hdisc hΛ' hround'

/-- **Theorem 1(b) (General / Sparse Regime — Spectral Dichotomy, 100% Unconditional).**
Matches `AUDIT_SPRINT1_F3.md` §3.2(3) and `PROOFS_SPECTRAL_AKS.md` Theorem 1(b) verbatim.
For every `ε ∈ (0, 1]`, `β ∈ (0, 1]`, `n ≥ n_1(ε, β)`, and EVERY `n`-vertex simple graph `G`
with `λ_max(PAP) ≤ n^(1 - β)` (arbitrary density `d(G) ∈ [0, 1]`):
1. Either `∃ I` independent with `|I| ≥ n^{a'(ε, β)} ≥ n^{β ε / (66 ln(17/√ε))}`, OR
2. `∃ R` `(1 + ε)`-nearly regular with `δ(G[R]) ≥ 1` and
   `|R| > (1/10)√ε n^{1 - 3β/4} ≥ (1/10)√ε n^{1/4} > n^{a'(ε, β)}`. -/
theorem theorem1b_spectral_dichotomy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1 ε β ≤ (n : ℝ)) :
    (∃ I : Finset (Fin n),
      IsIndepSet G I ∧
      (n : ℝ) ^ (a_prime ε β) ≤ (I.card : ℝ) ∧
      (n : ℝ) ^ (β * ε / (66 * Real.log (17 / Real.sqrt ε))) ≤ (n : ℝ) ^ (a_prime ε β)) ∨
    (∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      (1 / 10 : ℝ) * Real.sqrt ε * (n : ℝ) ^ (1 - 3 / 4 * β) < (R.card : ℝ) ∧
      (1 / 10 : ℝ) * Real.sqrt ε * (n : ℝ) ^ ((1 : ℝ) / 4) ≤
        (1 / 10 : ℝ) * Real.sqrt ε * (n : ℝ) ^ (1 - 3 / 4 * β) ∧
      (n : ℝ) ^ (a_prime ε β) < (1 / 10 : ℝ) * Real.sqrt ε * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hb := n1_implies_thm1b_bounds hε0 hε1 hβ0 hβ1 hn1
  rcases hb with ⟨hn_ge2_r, hcase1, hmlb_eq, hp0_bounds, hm0_le, hspec_ok, hround_ok,
    hbranch2_beat, hbranch2_mono⟩
  have hn2 : 2 ≤ n := by exact_mod_cast hn_ge2_r
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set a : ℝ := 3 * β / (4 * C_sp ε)
  set p_0 : ℝ := (n : ℝ) ^ (-a)
  by_cases hsparse : combDensity G Finset.univ < p_0
  · -- Case 1: Sparse (d(G) < n^(-a)) → Turán yields α(G) ≥ n^(a'(ε, β))
    left
    rcases turan_indep_set G hn2 with ⟨I, hI_ind, hI_turan⟩
    have hden_lt : ((n : ℝ) - 1) * combDensity G Finset.univ + 1 < (n : ℝ) ^ (1 - a) + 1 := by
      have hd0 : 0 ≤ combDensity G Finset.univ := combDensity_nonneg G Finset.univ (by simpa using hn2)
      have h1 : ((n : ℝ) - 1) * combDensity G Finset.univ < (n : ℝ) * p_0 := by
        have hlt1 : ((n : ℝ) - 1) * combDensity G Finset.univ ≤ (n : ℝ) * combDensity G Finset.univ := by
          nlinarith
        have hlt2 : (n : ℝ) * combDensity G Finset.univ < (n : ℝ) * p_0 :=
          mul_lt_mul_of_pos_left hsparse hn_pos
        linarith
      have h2 : (n : ℝ) * p_0 = (n : ℝ) ^ (1 - a) := by
        dsimp [p_0]
        conv_rhs => rw [show (1 - a : ℝ) = 1 + (-a) by ring]
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      linarith
    have hden_pos : 0 < ((n : ℝ) - 1) * combDensity G Finset.univ + 1 := by
      have hd0 := combDensity_nonneg G Finset.univ (by simpa using hn2)
      nlinarith
    have hturan_gt : (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ≤ (I.card : ℝ) := by
      have hdiv := div_le_div_of_nonneg_left hn_pos.le hden_pos hden_lt.le
      linarith
    have hna'_le : (n : ℝ) ^ (a_prime ε β) ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      -- Equivalently n^(a') * (n^(1-a) + 1) ≤ n ⟺ 1 + n^(-(1-a)) ≤ n^(a - a')
      have hmul := mul_le_mul_of_nonneg_right hcase1 (Real.rpow_pos_of_pos hn_pos (1 - a + a_prime ε β)).le
      have hlhs : (1 + (n : ℝ) ^ (-(1 - a))) * (n : ℝ) ^ (1 - a + a_prime ε β) =
          (n : ℝ) ^ (a_prime ε β) * ((n : ℝ) ^ (1 - a) + 1) := by
        rw [add_mul, one_mul, ← Real.rpow_add hn_pos]
        have h1 : -(1 - a) + (1 - a + a_prime ε β) = a_prime ε β := by ring
        have h2 : (n : ℝ) ^ (1 - a + a_prime ε β) = (n : ℝ) ^ (a_prime ε β) * (n : ℝ) ^ (1 - a) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [h1, h2]; ring
      have hrhs : (n : ℝ) ^ (a - a_prime ε β) * (n : ℝ) ^ (1 - a + a_prime ε β) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        have h1 : (a - a_prime ε β) + (1 - a + a_prime ε β) = 1 := by ring
        rw [h1, Real.rpow_one]
      linarith
    have hmono_exp : (n : ℝ) ^ (β * ε / (66 * Real.log (17 / Real.sqrt ε))) ≤
        (n : ℝ) ^ (a_prime ε β) :=
      Real.rpow_le_rpow_of_exponent_le hn_gt1.le (a_prime_lower_bound hε0 hε1 hβ0).le
    exact ⟨I, hI_ind, le_trans hna'_le hturan_gt, hmono_exp⟩
  · -- Case 2: Dense (d(G) ≥ p_0 = n^(-a)) → Theorem 1(a) yields |R| > (1/10)√ε n^(1 - 3β/4)
    right
    push Not at hsparse
    rcases theorem1a_dense_nonasymptotic G hn2 hε0 hε1 hp0_bounds.1 hspec hsparse
        hm0_le hspec_ok hround_ok with
      ⟨R, hR_reg, hR_pos, hR_card, _⟩
    have hR_card' : (1 / 10 : ℝ) * Real.sqrt ε * (n : ℝ) ^ (1 - 3 / 4 * β) < (R.card : ℝ) := by
      have : (1 / 10 : ℝ) * Real.sqrt ε * p_0 ^ C_sp ε * (n : ℝ) =
          (1 / 10 : ℝ) * Real.sqrt ε * (p_0 ^ C_sp ε * (n : ℝ)) := by ring
      rw [this, hmlb_eq] at hR_card
      exact hR_card
    exact ⟨R, hR_reg, hR_pos, hR_card', hbranch2_mono, hbranch2_beat⟩

/-- **Theorem 1(b) (Unconditional Near-Regular Induced Subgraph Bound).**
For every `ε ∈ (0, 1]`, `β ∈ (0, 1]`, `n ≥ n_1(ε, β)`, and EVERY `n`-vertex simple graph `G`
with `λ_max(PAP) ≤ n^(1 - β)`, there exists `R ⊆ Fin n` such that `G[R]` is `(1 + ε)`-nearly
regular and `|R| ≥ n^{a'(ε, β)} ≥ n^{β ε / (66 ln(17/√ε))}`. -/
theorem theorem1b_unconditional_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1 ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (a_prime ε β) ≤ (R.card : ℝ) ∧
      (n : ℝ) ^ (β * ε / (66 * Real.log (17 / Real.sqrt ε))) ≤ (R.card : ℝ) := by
  rcases theorem1b_spectral_dichotomy G hε0 hε1 hβ0 hβ1 hspec hn1 with
    ⟨I, hI_ind, hI_a', hI_exp⟩ | ⟨R, hR_reg, _, hR_card, hmono, hbeat⟩
  · exact ⟨I, isNearlyRegular_of_isIndepSet G I (1 + ε) hI_ind, hI_a', le_trans hI_exp hI_a'⟩
  · have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
      have hb := (n1_implies_thm1b_bounds hε0 hε1 hβ0 hβ1 hn1).1
      linarith
    have hmono_exp : (n : ℝ) ^ (β * ε / (66 * Real.log (17 / Real.sqrt ε))) ≤
        (n : ℝ) ^ (a_prime ε β) :=
      Real.rpow_le_rpow_of_exponent_le hn_gt1.le (a_prime_lower_bound hε0 hε1 hβ0).le
    have hR_ge : (n : ℝ) ^ (a_prime ε β) ≤ (R.card : ℝ) := by linarith
    exact ⟨R, hR_reg, hR_ge, le_trans hmono_exp hR_ge⟩

/-- **Theorem 1(b) Explicit Specialization at `β = 1 / 2`.**
Every graph on `n ≥ n_1(ε, 1/2)` vertices with `λ_max(PAP) ≤ √n` contains a `(1 + ε)`-nearly
regular induced subgraph of size at least `n^{ε / (132 ln(17/√ε))}`. -/
theorem theorem1b_beta_half {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ ((1 : ℝ) / 2)))
    (hn1 : n1 ε (1 / 2) ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (ε / (132 * Real.log (17 / Real.sqrt ε))) ≤ (R.card : ℝ) := by
  have hspec' : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    have : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rwa [this]
  rcases theorem1b_unconditional_bound G hε0 hε1 (by norm_num) (by norm_num) hspec' hn1 with
    ⟨R, hR_reg, _, hR_exp⟩
  refine ⟨R, hR_reg, ?_⟩
  have heq : (1 / 2 : ℝ) * ε / (66 * Real.log (17 / Real.sqrt ε)) =
      ε / (132 * Real.log (17 / Real.sqrt ε)) := by ring
  rwa [heq] at hR_exp

end Theorem1Assembly

end SpectralAKS
