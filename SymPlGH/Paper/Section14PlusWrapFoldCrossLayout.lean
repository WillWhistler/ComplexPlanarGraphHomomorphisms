module

public import SymPlGH.Paper.Section14PlusWrapFoldCross
public import SymPlGH.Paper.Section14PlusWrapFoldNe

/-!
# Crossing choices in the product layout

The factorization may use any representative of the top of the inner row.
The choice has to describe the same line for all such representatives.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (finTypeBits)

variable {K V P A S : Type} [Field K] [AddCommGroup V] [Module K V]
  {nR nP r' : ℕ} (hD : nR * nP ≤ r') (hP : 0 < nP) (hR : 0 < nR)
  (dirs : Fin nR → V) (tops : Fin nP → P) {vw vi : V} {kw ki : P}

/-- Pair the code of the actual image direction with a code of its top. -/
theorem wrapCrossStep_act_layout (hs : Function.Surjective tops) (Ω : P → V →ₗ[K] V) (move : P → P)
    (hrow : ∃ a : K, a ≠ 0 ∧ vw = a • Ω ki vi)
    (htop : move ki = kw) (hdir : lineDir K vw ∈ Set.range dirs) :
    WrapCodeAct hD (plusCodeDir hP hR dirs) (plusCodeTop hP tops) K
      (wrapCrossStep hD (plusCodeDir hP hR dirs) (plusCodeTop hP tops) Ω move) vw vi kw ki := by
  refine wrapCrossStep_act hD _ _ Ω move hrow htop ?_
  obtain ⟨i, hi⟩ := hdir
  obtain ⟨j, hj⟩ := hs kw
  refine ⟨finProdFinEquiv (i, j), ?_, ?_⟩
  · rw [plusCodeDir_castLE hD hP hR, plusFinProd_divNat]
    exact hi
  · rw [plusCodeTop_castLE hD hP, plusFinProd_modNat]
    exact hj

/-- The identity code suffices for an empty crossing acting by a nonzero scalar. -/
theorem wrapCross_id_act_layout (hline : ∀ j, lineDir K (dirs j) = dirs j)
    (hk : kw = ki) (hrow : ∃ a : K, a ≠ 0 ∧ vw = a • vi) :
    WrapCodeAct hD (plusCodeDir hP hR dirs) (plusCodeTop hP tops) K id vw vi kw ki := by
  refine ⟨LinearMap.id, hrow, ?_⟩
  intro e _ ht
  refine ⟨?_, ht.trans hk.symm⟩
  simp only [id_eq, LinearMap.id_apply, plusCodeDir_castLE hD hP hR, hline]

variable (next : A → S → S) (mapX : A → S → Fin nP → V →ₗ[K] V)

private theorem wrapCross_maps_length (Ω : A → S → V →ₗ[K] V) :
    ∀ (l : List A) (s : S), (threadMaps next Ω l s).length = l.length
  | [], _ => rfl
  | _ :: l, s => by simp only [threadMaps, List.length_cons, wrapCross_maps_length Ω l]

/-- Read the crossing factorization at the incoming code. Its direction is
independent of which code represents the top of the inner row. -/
theorem wrapCross_gateFac_act (l : List A) (s : S)
    (hrep : ki ∈ Set.range tops) (hk : kw = ki)
    (hl : l ≠ [] ∨ ∀ j, lineDir K (dirs j) = dirs j)
    (hfac : ∀ g, tops g = ki → ∃ a : K, a ≠ 0 ∧
      vw = a • linComp (threadMaps next (fun b st => mapX b st g) l s) vi)
    (hclose : ∀ g, tops g = ki → ∀ j < l.length,
      lineDir K (linComp ((threadMaps next (fun b st => mapX b st g) l s).drop j) vi) ∈ Set.range dirs) :
    WrapCodeAct hD (plusCodeDir hP hR dirs) (plusCodeTop hP tops) K
      (threadRun next (plusDirStepCodeT dirs mapX) l s) vw vi kw ki := by
  obtain ⟨g, hg⟩ := hrep
  refine ⟨linComp (threadMaps next (fun b st => mapX b st g) l s), hfac g hg, ?_⟩
  rintro e ⟨a, ha, hvi⟩ ht
  have he : tops e.modNat = ki := (plusCodeTop_castLE hD hP tops e).symm.trans ht
  let Ω := fun b st => mapX b st e.modNat
  rw [threadRun_stepT_eq dirs mapX e.modNat l s e rfl]
  have hc : ∀ j < l.length, dirSteps K ((threadMaps next Ω l s).drop j)
       (plusCodeDir hP hR dirs (Fin.castLE hD e)) ∈ Set.range dirs := by
    intro j hj
    have hcl := hclose e.modNat he j hj
    rw [hvi, map_smul, lineDir_smul ha] at hcl
    have hn : (threadMaps next Ω l s).drop j ≠ [] := by
      intro h
      rw [List.drop_eq_nil_iff, wrapCross_maps_length] at h
      exact Nat.not_le_of_lt hj h
    rw [dirSteps_eq_lineDir_linComp _ hn]
    exact hcl
  obtain ⟨hd, hte⟩ := plusDirStepCode_run_dir hD hP hR dirs tops Ω l s e hc
  refine ⟨hd.trans ?_, hte.trans (ht.trans hk.symm)⟩
  have hdir : dirSteps K (threadMaps next Ω l s) (plusCodeDir hP hR dirs (Fin.castLE hD e)) =
      lineDir K (linComp (threadMaps next Ω l s) (plusCodeDir hP hR dirs (Fin.castLE hD e))) := by
    rcases hl with hl | hline
    · exact dirSteps_eq_lineDir_linComp _ (threadMaps_ne_nil l s hl) _
    · rw [lineDir_linComp, plusCodeDir_castLE hD hP hR, hline]
  refine hdir.trans ?_
  obtain ⟨b, hb, hbe⟩ := hfac e.modNat he
  obtain ⟨c, hcn, hcg⟩ := hfac g hg
  have h := congrArg (lineDir K) (hbe.symm.trans hcg)
  rw [lineDir_smul hb, lineDir_smul hcn, hvi, map_smul, map_smul, lineDir_smul ha, lineDir_smul ha] at h
  exact h

/-- Assemble the choice from the table of the selected letters, their
factorization on the actual inner row and closure for their suffixes. -/
theorem plusWrapTableChooseP_gateFac {Q B H Cls : Type} [Fintype H] [DecidableEq H]
    [Fintype S] [DecidableEq S] [Fintype Cls] {eQ : BitEncoding Q}
    (tabP : Program Q (WrapEffect H (S × (Fin (nR * nP) → Fin (nR * nP)))) eQ (finTypeBits _))
    (insideP : Program Q H eQ (finTypeBits H)) (initP : Program Q S eQ (finTypeBits S))
    (hrC : Fintype.card Cls * (nR * nP) ^ (nR * nP) ≤ r') (clOf : S → Cls)
    (outer : B → H → H) (readB : B → H → A) (q : Q) (bs : List B) (l : List A) (s : S)
    (ht : tabP.run q = WrapEffect.ofList outer readB (plusWrapFoldUpd next (plusDirStepCodeT dirs mapX)) bs)
    (hlabs : WrapEffect.labels outer readB bs (insideP.run q) = l)
    (hs : initP.run q = s)
    (hrep : ki ∈ Set.range tops) (hk : kw = ki)
    (hl : l ≠ [] ∨ ∀ j, lineDir K (dirs j) = dirs j)
    (hfac : ∀ g, tops g = ki → ∃ a : K, a ≠ 0 ∧
      vw = a • linComp (threadMaps next (fun b st => mapX b st g) l s) vi)
    (hclose : ∀ g, tops g = ki → ∀ j < l.length,
      lineDir K (linComp ((threadMaps next (fun b st => mapX b st g) l s).drop j) vi) ∈ Set.range dirs) :
    ∃ f : Fin (nR * nP) → Fin (nR * nP),
      (plusWrapTableChooseP tabP insideP initP hrC clOf).run q =
        plusWrapChoiceOf hrC (clOf (threadNext next l s)) f ∧
      WrapCodeAct hD (plusCodeDir hP hR dirs) (plusCodeTop hP tops) K f vw vi kw ki := by
  refine ⟨_, ?_, wrapCross_gateFac_act hD hP hR dirs tops next mapX l s hrep hk hl hfac hclose⟩
  rw [plusWrapTableChooseP_run tabP insideP initP hrC clOf outer readB next _ q bs ht, hlabs, hs]


end SymPlGH.Paper.Section14Record
