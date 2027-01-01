module

public import SymPlGH.Paper.Section14PlusWrapFold

/-!
# Lemma 14.36 at the table of `D⁺`: the choice of a wrap by a fold over a nonempty list of letters

Along a nonempty list of maps the steps of a direction only see its line: the last step is a direction of the line of
the image (`dirSteps_lineDir_of_ne`). So when the wrap has at least one letter, the fold has the hypothesis `hact`
without asking the directions to be the fixed vectors of their lines (`plusWrap_hact_of_foldT_ne`): every code reached
is the direction of a nonzero multiple of the value of the wrap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

section Steps

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- **Along a nonempty list of maps the steps of a direction depend on its line only.** -/
theorem dirSteps_lineDir_of_ne : ∀ (fs : List (V →ₗ[K] V)), fs ≠ [] → ∀ x : V,
    dirSteps K fs (lineDir K x) = dirSteps K fs x
  | [], h, _ => absurd rfl h
  | [f], _, x => by
      simp only [dirSteps, List.foldr_cons, List.foldr_nil, dirStep]
      exact lineDir_map_lineDir f x
  | f :: f' :: fs, _, x => by
      have ih := dirSteps_lineDir_of_ne (f' :: fs) (List.cons_ne_nil _ _) x
      simp only [dirSteps, List.foldr_cons] at ih ⊢
      rw [ih]

/-- **Along a nonempty list of maps the steps of a direction are the direction of the image under the composite.** -/
theorem dirSteps_eq_lineDir_linComp (fs : List (V →ₗ[K] V)) (hne : fs ≠ []) (x : V) :
    dirSteps K fs x = lineDir K (linComp fs x) := by
  rw [lineDir_linComp, dirSteps_lineDir_of_ne fs hne]

/-- **The steps of the direction of a nonzero multiple** along a nonempty list of maps. -/
theorem dirSteps_smul_of_ne (fs : List (V →ₗ[K] V)) (hne : fs ≠ []) {a : K} (ha : a ≠ 0) (x : V) :
    dirSteps K fs (a • x) = dirSteps K fs x := by
  rw [dirSteps_eq_lineDir_linComp fs hne, dirSteps_eq_lineDir_linComp fs hne, map_smul, lineDir_smul ha]

end Steps

section TableTop

attribute [local instance] Classical.propDecidable

variable {K V P : Type} [Field K] [AddCommGroup V] [Module K V] {nR nP r' : ℕ} (hD : nR * nP ≤ r') (hP : 0 < nP)
  (hR : 0 < nR) (dirs : Fin nR → V) (tops : Fin nP → P) {A S : Type} (Ωt : A → S → Fin nP → V →ₗ[K] V)
  {next : A → S → S}

/-- The maps of a nonempty list of letters form a nonempty list. -/
theorem threadMaps_ne_nil {Ωl : A → S → V →ₗ[K] V} : ∀ (l : List A) (s : S), l ≠ [] → threadMaps next Ωl l s ≠ []
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => by simp [threadMaps]

/-- **The map of the fold at the top part has the hypothesis `hact` at a nonempty list of letters**: as
`plusWrap_hact_of_foldT`, the directions being arbitrary vectors (not asked to be the fixed vectors of their lines). -/
theorem plusWrap_hact_of_foldT_ne (l : List A) (hl : l ≠ []) (s : S) (vw vi : V) (kw ki : P)
    (hvw : vw ≠ 0) (hk : kw = ki)
    (hΩ : ∀ e : Fin (nR * nP), plusCodeTop hP tops (Fin.castLE hD e) = ki →
      ∃ c : K, c ≠ 0 ∧ vw = c • linComp (threadMaps next (fun a s => Ωt a s e.modNat) l s) vi)
    (hclose : ∀ e : Fin (nR * nP), (∃ a : K, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki → ∀ j < l.length,
        dirSteps K ((threadMaps next (fun a s => Ωt a s e.modNat) l s).drop j)
          (plusCodeDir hP hR dirs (Fin.castLE hD e)) ∈ Set.range dirs) :
    ∀ e : Fin (nR * nP), (∃ a : K, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (∃ b : K, b ≠ 0 ∧ vw = b • plusCodeDir hP hR dirs (Fin.castLE hD (threadRun next (plusDirStepCodeT dirs Ωt) l s e))) ∧
        plusCodeTop hP tops (Fin.castLE hD (threadRun next (plusDirStepCodeT dirs Ωt) l s e)) = kw := by
  intro e he hte
  rw [threadRun_stepT_eq dirs Ωt e.modNat l s e rfl]
  obtain ⟨h1, h2⟩ := plusDirStepCode_run_dir hD hP hR dirs tops (fun a s => Ωt a s e.modNat) l s e (hclose e he hte)
  refine ⟨?_, by rw [h2, hte, hk]⟩
  obtain ⟨c, hc, hv⟩ := hΩ e hte
  obtain ⟨a, ha, hvi⟩ := he
  have hw : vw = (c * a) • linComp (threadMaps next (fun a s => Ωt a s e.modNat) l s)
      (plusCodeDir hP hR dirs (Fin.castLE hD e)) := by
    rw [hv, hvi, map_smul, smul_smul]
  have hne : linComp (threadMaps next (fun a s => Ωt a s e.modNat) l s) (plusCodeDir hP hR dirs (Fin.castLE hD e)) ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hw
    exact hvw hw
  obtain ⟨b, hb, hL⟩ := lineDir_spec (K := K) hne
  refine ⟨c * a * b, mul_ne_zero (mul_ne_zero hc ha) hb, ?_⟩
  rw [hw, hL, h1, dirSteps_eq_lineDir_linComp _ (threadMaps_ne_nil l s hl), smul_smul]

end TableTop

end SymPlGH.Paper.Section14Record
