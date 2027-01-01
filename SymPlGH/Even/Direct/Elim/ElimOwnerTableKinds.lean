module

public import SymPlGH.Even.Direct.Elim.ElimOwnerFlow
public import SymPlGH.Even.Direct.StripPositions
public import SymPlGH.Even.Direct.LetterFitElim

/-!
# The tables of the route are typed when their coupons are

Lemmas 14.34 and 14.37 (the values of the tables of the route: at a transport the new
current under its member, at an island strip its far word and its dual, at an island leaf the passages of its target),
at the typed datum (Lemmas 13.25 and 14.37).

The value of a table of the route (`routeTabVOf`) reads the segments of the target of its coupon under their members.
When the entry reads one run from the left lift of its output (a transport, an island strip) or the lifts of a leaf on
its target (an island leaf), the value carries the letters read by the entry, the segments of the target are of one
letter each spelling it, the members of the target segments are the values of the outer ends of their letters and these
ends are typed, the value is typed at the lifts of its turn coordinates (`tableTyped_routeTabVOf`); every other table
value is a word of literals.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (mem : ℕ × Bool × Bool × ℕ → AccTerm) (rail : Letter → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (ws0 : WordProgram) (valT : (ℕ × ℕ) × Bool → AccTerm) (leaf fr : ℕ → H)
  (hpos : ∀ a, 0 < R₀.readerCount a) (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ)
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (p : MacroState) (v : MacroVertex)

/-- The value of a selection of segments under members read through a map. -/
theorem leafTableVal_map {G G' : Type} (f : G → G') (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G) :
    (leafTableVal (R := R₀) l ms).map f = leafTableVal l (ms.map f) := by
  rw [leafTableVal, leafTableVal, segSel_map, leafMems_map]

/-- **A table of the route is typed when its coupon is** (Lemmas 14.34 and 14.37): the entry of the table
reads one run from the left lift of its output at a transport and at an island strip, and the lifts of a leaf on its
target at an island leaf; the value carries the letters read by the entry; the segments of the target are of one letter
each, spelling it, a transport writing at least one, a strip the far word, its source and the dual of the far word, the
source of permutation one; and the letters the value reads are off the rails. -/
theorem tableTyped_routeTabVOf (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    {l s t : ℕ} (hl : NT.listOne l = true)
    {e : OExpr R₀.signature ((portWordAt (compressWords progOf addrOf p) (ra s, false)).map X.letterOf)
      ((portWordAt (compressWords progOf addrOf p) (ra t, false)).map X.letterOf)}
    (he : X.table l (portWordAt (compressWords progOf addrOf p) (ra s, false))
      (portWordAt (compressWords progOf addrOf p) (ra t, false)) = some e)
    (hrunT : l = transportLabel → ReadsInRunAt T e)
    (hrunS : ∀ sh, coreOf l = some (.sl sh) → ReadsInRunAt T e)
    (hleafD : ∀ sh, coreOf l = some (.dl sh) → ∀ ρ : H, T.readLifts ρ e =
      leafLiftsL (leftLift T.σ (((compressWords progOf addrOf p).word (ra t)).map X.letterOf) ρ)
        (((compressWords progOf addrOf p).word (ra t)).map fun y => T.σ (X.letterOf y)))
    (hlet : ∀ msIn, LettersRead X (compressWords progOf addrOf p) P (.table l (ra s, false) (ra t, false))
      ((routeTabVOf hpos X progOf addrOf segsAt transportLabel coreOf (stripLetterVal segsAt) p v l (ra s) (ra t)
        msIn ((segsAt p (ra t)).map mem)).getD (.lit [])))
    (hseg : (segsAt p (ra t)).length = (ws0.word t).length)
    (hone : ∀ x ∈ segsAt p (ra t), P.len x.1 = 1)
    (hspell : segsLetters X.letterOf P (segPairs (segsAt p (ra t))) =
      ((compressWords progOf addrOf p).word (ra t)).map X.letterOf)
    (htr : l = transportLabel → segsAt p (ra t) ≠ [])
    (hstr : ∀ sh, coreOf l = some (.sl sh) → ∃ σs, segsAt p (ra t) = σs ++ (segsAt p (ra s) ++ dualSegs σs) ∧
      wordPerm T.σ (segsLetters X.letterOf P (segPairs (segsAt p (ra s)))) = 1)
    (hoffT : l = transportLabel → rail (((compressWords progOf addrOf p).word (ra t)).getD 0 (0, false)) = false)
    (hoffS : ∀ sh, coreOf l = some (.sl sh) → ∀ σs, segsAt p (ra t) = σs ++ (segsAt p (ra s) ++ dualSegs σs) →
      ∀ i < (ws0.word t).length, (i < σs.length ∨ σs.length + (segsAt p (ra s)).length ≤ i) →
        rail (((compressWords progOf addrOf p).word (ra t)).getD i (0, false)) = false)
    (hoffD : ∀ sh, coreOf l = some (.dl sh) → ∀ i < (ws0.word t).length,
      rail (((compressWords progOf addrOf p).word (ra t)).getD i (0, false)) = false) :
    TableTyped T X (compressWords progOf addrOf p) NT ra cutsAt (segsAt p) mem
      (routeTabVOf hpos X progOf addrOf segsAt transportLabel coreOf (stripLetterVal segsAt) p v) rail
      (turnCoords X letterCup (compressWords progOf addrOf p)) st tw P ws0 valT leaf fr l s t := by
  intro ρ ms hmem hT V hV
  set B := segsAt p (ra t) with hB
  set A := segsAt p (ra s) with hA
  set ev : AccTerm → H := AccTerm.eval leaf fr with hev
  have hE : CExpr.expandVars X (compressWords progOf addrOf p) (.table l (ra s, false) (ra t, false)) =
      some (⟨_, _, e⟩, []) := by
    simp only [CExpr.expandVars, he, Option.map_some]
  have hletV : decoSelLetters X.letterOf P (V.map ev) = Expr.readLetters e := by
    rw [decoSelLetters_map]
    have h := hlet ms _ _ hE
    rw [hV, Option.getD_some] at h
    exact h
  -- the outer end of an output letter off the rails is typed by the member of its segment
  have hend : ∀ i < B.length, rail (((compressWords progOf addrOf p).word (ra t)).getD i (0, false)) = false →
      TypesPort T X.letterOf st tw P ((segPairs B).getD i (0, false))
        (placeLift T.σ (((compressWords progOf addrOf p).word (ra t)).map X.letterOf) ρ i *
          ev (mem (B.getD i (0, false, false, 0)))) := by
    intro i hi hoffi
    have hi0 : i < (ws0.word t).length := by rw [← hseg]; exact hi
    have hpos' : ((t, i), true).1 ∈ Expr.positions ws0 (.coupon l s t) :=
      List.mem_flatMap.mpr ⟨t, by simp [Expr.addresses], (Expr.mem_posWord ws0).mpr ⟨rfl, hi0⟩⟩
    have h := (endTyped_coupon_tgt T X (compressWords progOf addrOf p) NT ra cutsAt st tw P (segsAt p) l s t ρ _ i).mp
      (hT ((t, i), true) hpos' hoffi)
    rw [← hB] at h
    rw [hmem i hi]
    have hp : (segPairs B).getD i (0, false) =
        ((B.getD i (0, false, false, 0)).1, (B.getD i (0, false, false, 0)).2.1) := by
      simp only [segPairs, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases B[i]? <;> rfl
    rw [hp]
    exact h
  by_cases htl : l = transportLabel
  · -- a transport: the new current under its member
    rw [routeTabVOf_transport hpos X progOf addrOf segsAt transportLabel coreOf _ p v htl, Option.some.injEq,
      ← hB] at hV
    subst hV
    obtain ⟨b₀, Bt, hB₀⟩ := List.exists_cons_of_ne_nil (htr htl)
    have h := hend 0 (by rw [hB₀]; simp) (hoffT htl)
    rw [hB₀] at h hletV ⊢
    simp only [segPairs, List.map_cons, List.getD_cons_zero, placeLift, List.take_zero, wordPerm_nil, one_mul] at h
    rw [segSel_map] at hletV ⊢
    simp only [List.headD_cons, List.map_cons, List.map_nil] at hletV ⊢
    exact typedSelLH_transportVal letterCup (outPC T X (compressWords progOf addrOf p)) hl he (hrunT htl) b₀
      (ev (mem b₀)) hletV ρ h
  · cases hk : coreOf l with
    | none =>
        rw [routeTabVOf_summed hpos X progOf addrOf segsAt transportLabel coreOf _ p v htl (by simp [hk])
          (by simp [hk]) _ _ ms _ he, Option.some.injEq] at hV
        subst hV
        trivial
    | some k =>
        cases k with
        | sl sh =>
            -- an island strip: the far word and its dual under their members
            rw [routeTabVOf_sl hpos X progOf addrOf segsAt transportLabel coreOf _ p v htl hk] at hV
            obtain ⟨σs, hσs, hA1⟩ := hstr sh hk
            have hlB : B.length = σs.length + (A.length + σs.length) := by
              rw [hσs]; simp [dualSegs]
            have hkk : (B.length - A.length) / 2 = σs.length := by omega
            simp only [stripLetterVal] at hV
            rw [← hB, ← hA, hkk, Option.some.injEq] at hV
            subst hV
            have htake : B.take σs.length = σs := by rw [hσs, List.take_left' rfl]
            have hmt : (B.map mem).take σs.length = σs.map mem := by rw [← List.map_take, htake]
            have hmd : (B.map mem).drop (σs.length + A.length) = (dualSegs σs).map mem := by
              rw [← List.map_drop, hσs, ← List.append_assoc, List.drop_left' (by simp)]
            rw [htake, hmt, hmd] at hletV ⊢
            simp only [DecoSel.map, segSel_map] at hletV ⊢
            have honeB : ∀ x ∈ σs ++ (A ++ dualSegs σs), P.len x.1 = 1 := by rw [← hσs]; exact hone
            have hspellB : segsLetters X.letterOf P (segPairs (σs ++ (A ++ dualSegs σs))) =
                ((compressWords progOf addrOf p).word (ra t)).map X.letterOf := by rw [← hσs]; exact hspell
            refine typedSelLH_stripVal letterCup (outPC T X (compressWords progOf addrOf p)) hl he (hrunS sh hk) σs A
              _ _ (by simp) (by simp [dualSegs])
              honeB hspellB hA1 hletV ρ (fun i hi => ?_) (fun i hi => ?_)
            · have hiB : i < B.length := by omega
              have h := hend i hiB (hoffS sh hk σs hσs i (by rw [← hseg]; exact hiB) (Or.inl hi))
              have hgi : B.getD i (0, false, false, 0) = σs.getD i (0, false, false, 0) := by
                rw [hσs, List.getD_append _ _ _ _ hi]
              have hpi : (segPairs B).getD i (0, false) = (segPairs σs).getD i (0, false) := by
                rw [hσs, segPairs, List.map_append, List.getD_append _ _ _ _ (by simpa using hi)]
                rfl
              rw [hpi, hgi] at h
              have hm : ((σs.map mem).map ev).getD i 1 = ev (mem (σs.getD i (0, false, false, 0))) := by
                rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_map,
                  List.getD_eq_getElem _ _ hi]
              rw [hm]
              exact h
            · have hd : i < (dualSegs σs).length := by simpa [dualSegs] using hi
              have hiB : σs.length + A.length + i < B.length := by omega
              have h := hend _ hiB (hoffS sh hk σs hσs _ (by rw [← hseg]; exact hiB) (Or.inr (by omega)))
              have hgi : B.getD (σs.length + A.length + i) (0, false, false, 0) =
                  (dualSegs σs).getD i (0, false, false, 0) := by
                rw [hσs, ← List.append_assoc, List.getD_append_right _ _ _ _ (by simp), List.length_append]
                congr 1
                omega
              have hpi : (segPairs B).getD (σs.length + A.length + i) (0, false) =
                  (segPairs (dualSegs σs)).getD i (0, false) := by
                rw [hσs, ← List.append_assoc, segPairs, List.map_append,
                  List.getD_append_right _ _ _ _ (by simp)]
                simp only [List.length_map, List.length_append]
                congr 1
                omega
              rw [hpi, hgi] at h
              have hm : (((dualSegs σs).map mem).map ev).getD i 1 =
                  ev (mem ((dualSegs σs).getD i (0, false, false, 0))) := by
                rw [List.getD_eq_getElem _ _ (by simpa using hd), List.getElem_map, List.getElem_map,
                  List.getD_eq_getElem _ _ hd]
              rw [hm]
              exact h
        | dl sh =>
            -- an island leaf: the passages of its target under their members
            rw [routeTabVOf_dl hpos X progOf addrOf segsAt transportLabel coreOf _ p v htl hk,
              Option.some.injEq, ← hB] at hV
            subst hV
            rw [leafTableVal_map] at hletV ⊢
            refine typedSelLH_leafVal letterCup (outPC T X (compressWords progOf addrOf p)) hmate hl he (hleafD sh hk) B
              _ (by simp) hone hspell ρ
              fun i hi => ?_
            have h := hend i hi (hoffD sh hk i (by rw [← hseg]; exact hi))
            have hm : ((B.map mem).map ev).getD i 1 = ev (mem (B.getD i (0, false, false, 0))) := by
              rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_map,
                List.getD_eq_getElem _ _ hi]
            rw [hm]
            exact h
        | cl sh ch =>
            rw [routeTabVOf_summed hpos X progOf addrOf segsAt transportLabel coreOf _ p v htl (by simp [hk])
              (by simp [hk]) _ _ ms _ he, Option.some.injEq] at hV
            subst hV
            trivial
        | cu sh =>
            rw [routeTabVOf_summed hpos X progOf addrOf segsAt transportLabel coreOf _ p v htl (by simp [hk])
              (by simp [hk]) _ _ ms _ he, Option.some.injEq] at hV
            subst hV
            trivial
        | dp sh =>
            rw [routeTabVOf_summed hpos X progOf addrOf segsAt transportLabel coreOf _ p v htl (by simp [hk])
              (by simp [hk]) _ _ ms _ he, Option.some.injEq] at hV
            subst hV
            trivial

end Route

end SymPlGH.Record.Direct
