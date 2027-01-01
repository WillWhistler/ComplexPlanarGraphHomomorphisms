module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingLiftsIsland
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesBank
public import SymPlGH.Paper.Section14RecordPlusEntryIslandRestMatch

/-!
# The start data of the private copies of the readers at the root of a detached tree (Section 14.10; Lemma 14.37)

At a detached tree `.comp incl rest` and its evaluation, the island core after the reads of the bank wire beside the
identity of the empty word, the island sites with the bank start keep the start data of the readers
(`pairLifts_detached_root`) when the tree of the detached tree and the enlarged tree of its core do (`LiftRel`): the
reads of the bank wire are the same legs at the same right lift, the occurrences of the inclusion and of the equality
tensors are forced, and the tree is read at the right lift of the whole, the colour wire on its right twisting
trivially.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

section Vars

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws ws' : WordProgram} {d : ℕ}

/-- **Concatenated sites keep the start data** of concatenated pairs, without the output letters. -/
theorem pairVars_cat {c c' f f' g g' : CExpr R₀.signature} {sf sg : List (Option ℕ) × List (Option (Fin d))}
    (hf : PairVars T X ws ws' f f' sf) (hg : PairVars T X ws ws' g g' sg)
    (hk : CExpr.varKinds c = CExpr.varKinds f ++ CExpr.varKinds g)
    (hk' : CExpr.varKinds c' = CExpr.varKinds f' ++ CExpr.varKinds g')
    (hl : ∀ ρ, ∃ ρf, varLifts T (outPC T X ws) ρ c = varLifts T (outPC T X ws) ρf f ++ varLifts T (outPC T X ws) ρ g ∧
      varLifts T (outPC T X ws') ρ c' = varLifts T (outPC T X ws') ρf f' ++ varLifts T (outPC T X ws') ρ g') :
    PairVars T X ws ws' c c' (catSites sf sg) := by
  obtain ⟨f1, f2, f3, f5⟩ := hf
  obtain ⟨g1, g2, g3, g5⟩ := hg
  have hnf : (CExpr.varKinds f).length = nVars f := rfl
  have hnf' : (CExpr.varKinds f').length = nVars f' := rfl
  refine ⟨by simp [catSites, f1, g1, nVars, hk], by simp [catSites, shiftSrc, f2, g2, nVars, hk'], ?_, ?_⟩
  · intro o ho i hi
    simp only [catSites, List.mem_append, shiftSrc, List.mem_map] at ho
    rcases ho with ho | ⟨o', ho', rfl⟩
    · have := f3 o ho i hi; simp only [nVars, hk, List.length_append] at this ⊢; omega
    · obtain ⟨i', hi', rfl⟩ := Option.mem_map.mp hi
      have := g3 o' ho' i' hi'
      rw [f1]; simp only [nVars, hk, List.length_append] at this ⊢; omega
  · intro j i a hj hi
    by_cases hlt : j < sf.1.length
    · rw [getElem?_catSites_left hlt] at hj
      have hib : i < nVars f := f3 _ (List.mem_of_getElem? hj) i rfl
      rw [hk, List.getElem?_append_left hib] at hi
      obtain ⟨k1, k2⟩ := f5 j i a hj hi
      have hjb : j < (CExpr.varKinds f').length := by rw [hnf', ← f2]; exact hlt
      refine ⟨by rw [hk', List.getElem?_append_left hjb]; exact k1, fun ρ => ?_⟩
      obtain ⟨ρf, e1, e2⟩ := hl ρ
      rw [e1, e2, List.getElem?_append_left (by rw [length_varLifts]; exact hjb),
        List.getElem?_append_left (by rw [length_varLifts]; exact hib)]
      exact k2 ρf
    · obtain ⟨j₀, rfl⟩ : ∃ j₀, j = sf.1.length + j₀ := ⟨j - sf.1.length, by omega⟩
      rw [getElem?_catSites_right] at hj
      cases hsj : sg.1[j₀]? with
      | none => rw [hsj] at hj; cases hj
      | some o =>
          rw [hsj] at hj
          cases o with
          | none => cases hj
          | some i₀ =>
              simp only [Option.map_some, Option.some.injEq] at hj
              subst hj
              rw [hk, List.getElem?_append_right (by rw [hnf, ← f1]; omega), f1, hnf,
                show i₀ + nVars f - nVars f = i₀ by omega] at hi
              obtain ⟨k1, k2⟩ := g5 j₀ i₀ a hsj hi
              refine ⟨by rw [hk', List.getElem?_append_right (by rw [hnf', ← f2]; omega), hnf', f2,
                show nVars f' + j₀ - nVars f' = j₀ by omega]; exact k1, fun ρ => ?_⟩
              obtain ⟨ρf, e1, e2⟩ := hl ρ
              rw [e1, e2, List.getElem?_append_right (by rw [length_varLifts, hnf', ← f2]; omega),
                List.getElem?_append_right (by rw [length_varLifts, hnf, ← f1]; omega), length_varLifts,
                length_varLifts, hnf', hnf, f2, f1, show nVars f' + j₀ - nVars f' = j₀ by omega,
                show i₀ + nVars f - nVars f = i₀ by omega]
              exact k2 ρ


theorem pairVars_congr {c₁ c₁' c c' : CExpr R₀.signature} {s : List (Option ℕ) × List (Option (Fin d))}
    (h : PairVars T X ws ws' c c' s) (hk : CExpr.varKinds c₁ = CExpr.varKinds c)
    (hk' : CExpr.varKinds c₁' = CExpr.varKinds c')
    (hl : ∀ ρ, varLifts T (outPC T X ws) ρ c₁ = varLifts T (outPC T X ws) ρ c)
    (hl' : ∀ ρ, varLifts T (outPC T X ws') ρ c₁' = varLifts T (outPC T X ws') ρ c') :
    PairVars T X ws ws' c₁ c₁' s := by
  obtain ⟨h1, h2, h3, h5⟩ := h
  refine ⟨by simp [nVars, hk, h1], by simp [nVars, hk', h2], by simpa [nVars, hk] using h3, fun j i a hj hi => ?_⟩
  rw [hk] at hi
  obtain ⟨k1, k2⟩ := h5 j i a hj hi
  exact ⟨by rw [hk']; exact k1, fun ρ => by rw [hl, hl']; exact k2 ρ⟩

theorem PairLifts.of_vars {c c' : CExpr R₀.signature} {s : List (Option ℕ) × List (Option (Fin d))}
    (h : PairVars T X ws ws' c c' s) (hout : outLettersC X ws' c' = outLettersC X ws c) :
    PairLifts T X ws ws' c c' s :=
  ⟨h.1, h.2.1, h.2.2.1, hout, h.2.2.2⟩

/-- **An occurrence has no lift**: at a variable of kind `none` the lift is `none`. -/
theorem varLifts_of_kind_none (outP : CExpr R₀.signature → H) : ∀ (c : CExpr R₀.signature) (ρ : H) (i : ℕ),
    (CExpr.varKinds c)[i]? = some none → (varLifts T outP ρ c)[i]? = some none
  | .occ _, _, i, h => by cases i <;> simp [CExpr.varKinds, varLifts] at h ⊢
  | .read _, _, i, h => by cases i <;> simp [CExpr.varKinds] at h
  | .select ls, _, i, h => by
      simp only [CExpr.varKinds, List.getElem?_map] at h
      cases hi : ls[i]? <;> rw [hi] at h <;> simp at h
  | .table _ _ _, _, _, h | .identity _, _, _, h | .cup _, _, _, h | .cap _, _, _, h => by simp [CExpr.varKinds] at h
  | .comp f g, ρ, i, h => by
      simp only [CExpr.varKinds] at h
      simp only [varLifts]
      by_cases hl : i < (CExpr.varKinds f).length
      · rw [List.getElem?_append_left hl] at h
        rw [List.getElem?_append_left (by rw [length_varLifts]; exact hl)]
        exact varLifts_of_kind_none outP f ρ i h
      · rw [List.getElem?_append_right (by omega)] at h
        rw [List.getElem?_append_right (by rw [length_varLifts]; omega), length_varLifts]
        exact varLifts_of_kind_none outP g ρ _ h
  | .tensor f g, ρ, i, h => by
      simp only [CExpr.varKinds] at h
      simp only [varLifts]
      by_cases hl : i < (CExpr.varKinds f).length
      · rw [List.getElem?_append_left hl] at h
        rw [List.getElem?_append_left (by rw [length_varLifts]; exact hl)]
        exact varLifts_of_kind_none outP f _ i h
      · rw [List.getElem?_append_right (by omega)] at h
        rw [List.getElem?_append_right (by rw [length_varLifts]; omega), length_varLifts]
        exact varLifts_of_kind_none outP g ρ _ h

theorem varLifts_of_kinds_none (outP : CExpr R₀.signature → H) (c : CExpr R₀.signature) (ρ : H)
    (h : CExpr.varKinds c = [none]) : varLifts T outP ρ c = [none] := by
  have hl : (varLifts T outP ρ c).length = 1 := by rw [length_varLifts, h]; rfl
  have h0 := varLifts_of_kind_none (T := T) outP c ρ 0 (by rw [h]; rfl)
  rcases hv : varLifts T outP ρ c with _ | ⟨x, _ | ⟨y, z⟩⟩
  · rw [hv] at hl; simp at hl
  · rw [hv] at h0; simp at h0; rw [h0]
  · rw [hv] at hl; simp at hl

end Vars

/-! ## The root of a detached tree -/

section Root

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {RT : RecordDatum P.L} {H : Type} [Group H]
  (T : LiftedLetters RT P.R.letters H) (wsP more : WordProgram) {d : ℕ}
  (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)

set_option maxHeartbeats 1000000 in
/-- **The root of a detached tree**: at a detached tree `.comp incl rest` and its evaluation, the island core after the
reads of the bank wire beside the identity of the empty word, the island sites with the bank start keep the start data
of the readers when the tree `tm` and the enlarged tree `body` do, the colour wire on the right of the tree twisting
trivially and the two expressions writing the same letters. -/
theorem pairLifts_detached_root (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (hk : fc k = true) (x cT cF : Letter) (hx : IsBankLeg (lg 0 x))
    (hT : ∃ p, lg 1 cT = .identity p) (hF : ∃ p, lg 2 cF = .identity p)
    {one tm RL RR body : CExpr P.R.signature} (pCv pC : ℕ × Bool)
    (uo ut : WrapUnit P.R.signature) (hfo : fc uo.1 = true) (hno : uo.nVars = 1) (hft : fc ut.1 = true)
    (hnt : ut.nVars = 1)
    (hWU : wrapUnits (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)) =
      [uo] ++ (wrapUnits tm ++ [ut]))
    (hoK : CExpr.varKinds one = [none]) (hRL : cexprNoVars RL = true) (hRRK : CExpr.varKinds RR = [none])
    (hpC : outPC T P.X wsP (.identity pC) = 1)
    (hRpb : (Cat.readsAt ws lg 0 [x]).PortsBelow wsP.length)
    (e : ℕ × Bool) (l : ℕ) (pN root : ℕ × Bool) (lcu : ℕ) (pr pl : ℕ × Bool)
    (hout : outLettersC P.X (wsP ++ more) (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
        (.comp (.table l pN root) (.comp (.table lcu pr pl) body)))) =
      outLettersC P.X wsP (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
        (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))))
    (hTR : LiftRel T P.X wsP (wsP ++ more) fc c₁ tm body) :
    PairLifts T P.X wsP (wsP ++ more) (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
        (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)))
      (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
        (.comp (.table l pN root) (.comp (.table lcu pr pl) body))))
      (islandSitesB fc c₁ (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
        (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)))
      (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
        (.comp (.table l pN root) (.comp (.table lcu pr pl) body))))) := by
  obtain ⟨hPT, hrd⟩ := hTR
  set R := Cat.readsAt ws lg 0 [x] with hR
  -- the sites
  rw [islandSitesB_detached Cat ws P.X wsP fc c₁ lg hlg k hk x cT cF hx hT hF _ _ _ e l pN root]
  have hD : decoderUnits (CExpr.comp (.table lcu pr pl) body) = [] ++ (decoderUnits body ++ []) := by
    simp [decoderUnits]
  have hRo : (readoutUnits fc 0 [uo]).length = ([] : List (Fin P.R.signature.coupons × ℕ)).length := by
    simp [readoutUnits, hfo]
  have hS : islandSites fc c₁ (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))
      (.comp (.table lcu pr pl) body) =
      catSites ([], [some c₁]) (catSites (islandSites fc c₁ tm body) ([], [some c₁])) := by
    rw [islandSites_eq_U, hWU, hD, islandSitesU_append _ _ _ _ _ _ hRo, islandSitesU_append _ _ _ _ _ _ hrd]
    simp [islandSitesU, unitsForced_forced_single fc c₁ uo hfo hno, unitsForced_forced_single fc c₁ ut hft hnt]
    rfl
  rw [hS]
  -- the bank leg
  have hbank := reflSites_bankLeg (d := d) P.X wsP hx (Cat.emptyAddr ws, false)
  have hr : R = .tensor (lg 0 x) (.identity (Cat.emptyAddr ws, false)) := rfl
  rw [← hr] at hbank
  have hbR : ((reflSrc P.X wsP R, reflForced (d := d) P.X wsP R) : List (Option ℕ) × List (Option (Fin d))) =
      reflN (CExpr.varKinds R).length := by
    rw [hbank, hr]
    rcases hx with ⟨a, ha⟩ | ⟨p, hp⟩
    · rw [ha]; simp [isReadLeg, reflN, CExpr.varKinds]
    · rw [hp]; simp [isReadLeg, reflN, CExpr.varKinds]
  have hb1 := congrArg Prod.fst hbR
  have hb2 := congrArg Prod.snd hbR
  simp only at hb1 hb2
  rw [hb1, hb2]
  -- the virtual pair
  set q0 : CExpr P.R.signature := .identity (0, false) with hq0
  have hocc : PairVars T P.X wsP (wsP ++ more) (.occ k) q0
      (([], [some c₁]) : List (Option ℕ) × List (Option (Fin d))) :=
    ⟨rfl, rfl, by simp, fun j i a hj => by simp at hj⟩
  have hV := pairVars_cat (pairLifts_reflN more R hRpb).vars
    (pairVars_cat hocc (pairVars_cat hocc (pairVars_cat hPT.vars hocc
      (c := .comp tm (.occ k)) (c' := .comp body q0) rfl rfl (fun ρ => ⟨ρ, rfl, rfl⟩))
      (c := .comp (.occ k) (.comp tm (.occ k))) (c' := .comp q0 (.comp body q0)) rfl rfl (fun ρ => ⟨ρ, rfl, rfl⟩))
      (c := .comp (.occ k) (.comp (.occ k) (.comp tm (.occ k)))) (c' := .comp q0 (.comp q0 (.comp body q0)))
      rfl rfl (fun ρ => ⟨ρ, rfl, rfl⟩))
    (c := .comp R (.comp (.occ k) (.comp (.occ k) (.comp tm (.occ k)))))
    (c' := .comp R (.comp q0 (.comp q0 (.comp body q0)))) rfl rfl (fun ρ => ⟨ρ, rfl, rfl⟩)
  obtain ⟨pT, hpT⟩ := hT
  obtain ⟨pF, hpF⟩ := hF
  have hkRL := varKinds_nil_of_noVars RL hRL
  have hV' := pairVars_congr hV
    (c₁ := .comp (Cat.wrapOcc ws lg k [x] [cT, cF])
      (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)))
    (c₁' := .tensor (.identity e) (.comp R (.comp (.table l pN root) (.comp (.table lcu pr pl) body))))
    (by simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, CExpr.varKinds, hpT, hpF, hoK, hRRK, hkRL, hR])
    (by simp [CExpr.varKinds, hq0])
    (fun ρ => by
      simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, varLifts, hpT, hpF, hR, permLift, hpC,
        varLifts_of_kinds_none (T := T) _ one _ hoK, varLifts_of_kinds_none (T := T) _ RR _ hRRK,
        varLifts_nil_of_kinds (T := T) _ _ RL hkRL])
    (fun ρ => by simp [varLifts, hq0])
  have hsites : catSites (reflN (d := d) (CExpr.varKinds R).length)
      (catSites ([], [some c₁]) (catSites ([], [some c₁]) (catSites (islandSites fc c₁ tm body) ([], [some c₁])))) =
      ((reflN (d := d) (CExpr.varKinds R).length).1 ++ shiftSrc (reflN (d := d) (CExpr.varKinds R).length).2.length
          ([] ++ shiftSrc 1 (catSites ([], [some c₁]) (catSites (islandSites fc c₁ tm body) ([], [some c₁]))).1),
        (reflN (d := d) (CExpr.varKinds R).length).2 ++
          ([some c₁] ++ (catSites ([], [some c₁]) (catSites (islandSites fc c₁ tm body) ([], [some c₁]))).2)) := by
    simp [catSites, shiftSrc_shiftSrc]
  rw [← hsites]
  exact PairLifts.of_vars hV' hout

end Root

end SymPlGH.Paper.Section14Record
