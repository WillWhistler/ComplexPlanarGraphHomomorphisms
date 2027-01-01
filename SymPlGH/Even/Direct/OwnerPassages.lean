module

public import SymPlGH.Even.Direct.OwnerEndsReach

/-!
# The passages through a route owner are paths of its strand graph

Lemma 14.34 (the strands run through the gates, the passages, the genuine cups
and caps and the owners).

Two places of the target of a route owner joined by a strand of its recipe (`Expr.Conn`) carry letters of one strand
(`Expr.linked_of_conn`). Off the rails the two ends at the target of that strand have origins joined by the links off
the pairs of the cuts, and the output letters at the two places are those origins (`endOrig_tgt`), so the two output
letters are joined in the strand graph of the compiled recipe (`ownerPass_joined`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

section Passages

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (ws0 : WordProgram) (listOne : ℕ → Bool) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (chartL : ℕ → Bool) (lab : ℕ → List LabelSeg)

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **The output letter at a place of the target of a route owner has the origin of its end at the target**, the
end without a partner. -/
theorem output_endOrig {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0 listOne
      transportLabel coreOf chartL lab r)
    {K : ℕ} {x : ℕ × ℕ} {a : Bool} (hK : (Expr.tgtPos ws0 r)[K]? = some (x, a))
    (hne : endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 (x, !a) 0 ≠ .occOut) :
    StrandLink X ws letterCup carries tabOrig tabSteps (recipeC NT ws ra cutsAt r) (.inr K)
      (.inl (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 (x, !a) 0)) := by
  have hletOne : ∀ x ∈ Expr.positions ws0 r, letLen ws ra segs x = 1 := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hxa
    exact letLen_eq_one ws ra segs (F.readers.one _ ha) (by rw [F.readers.len _ ha]; exact hlt)
  have hKl : K < (Expr.tgtPos ws0 r).length := (List.getElem?_eq_some_iff.mp hK).1
  have hpos : x ∈ Expr.positions ws0 r := Expr.tgtPos_mem ws0 r (x, a) (List.mem_of_getElem? hK)
  have hall : ∀ xa ∈ Expr.tgtPos ws0 r, letLen ws ra segs xa.1 = 1 := fun xa hxa =>
    hletOne _ (Expr.tgtPos_mem ws0 r xa hxa)
  have ho := endOrig_tgt NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws r F.nodup F.readers.len F.words
    F.outLen 0 0 K x a hK 0 (by rw [hletOne _ hpos]; omega)
  rw [runStart_one ws ra segs hall hKl.le, hletOne _ hpos, show flipOff a 1 0 = 0 by cases a <;> rfl,
    Nat.add_zero] at ho
  exact ⟨by rw [F.outLetters]; exact hKl, hne, ho.symm⟩

include hws in
/-- **Two places of the target of a route owner joined by a strand of its recipe off the rails have joined output
letters** (Lemma 14.34). -/
theorem ownerPass_joined {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0 listOne
      transportLabel coreOf chartL lab r)
    {j j' : ℕ} (hconn : Expr.Conn ws0 listOne (letterSrcAt transportLabel coreOf) r (true, j) (true, j'))
    (hoff : ∀ x, Expr.placeLetter ws0 r (true, j) = some x → rail (Expr.letterOf ws0 x) = false) :
    Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps (recipeC NT ws ra cutsAt r)) (.inr j)
      (.inr j') := by
  set tsrc := letterSrcAt transportLabel coreOf with htsrc
  rcases Expr.linked_of_conn ws0 listOne tsrc r F.typed hconn with h | ⟨x, y, hx, hy, hxy⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact .refl _
  obtain ⟨⟨x', a⟩, hxa, hxe⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨⟨y', b⟩, hyb, hye⟩ := Option.map_eq_some_iff.mp hy
  simp only [↓reduceIte] at hxa hyb hxe hye
  subst hxe hye
  have hoffx := hoff x' hx
  have hposx : x' ∈ Expr.positions ws0 r := Expr.tgtPos_mem ws0 r (x', a) (List.mem_of_getElem? hxa)
  have hfree : Expr.joinPartner ws0 listOne tsrc r (x', !a) = none :=
    Expr.joinPartner_boundary ws0 listOne tsrc r F.nodup (x', !a)
      (Or.inr (List.mem_of_getElem? (Expr.tgtEnds_of_tgtPos ws0 hxa)))
  have hEL : Expr.EndLinked ws0 listOne tsrc r (x', !a) (y', !b) :=
    Expr.eqvGen_ends ws0 listOne tsrc F.nodup hxy (!a) (!b)
  have hoffF := Expr.offRails_of_letter F.labTyped F.typed F.cont F.railDual (e := (x', !a)) hoffx
  have hCL : Expr.CutLinked ws0 listOne tsrc (Expr.ownerCut ws0 listOne tsrc rail r) r (x', !a) (y', !b) :=
    Expr.cutLinked_of_endLinked (fun e'' h => Expr.not_ownerCut_of_free hfree hoffF h) hEL
  obtain ⟨-, hne0, hne1, hj⟩ := endOrig_joined_of_cutLinked NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
    tabSteps tabV rail TableOK ws0 listOne transportLabel coreOf chartL lab hws F hposx hoffx hCL
  have hjF := eqvGen_strandLink_of_F X ws letterCup carries tabOrig tabSteps _ _
    (eqvGen_strandLinkF_inl ws X letterCup carries tabOrig tabSteps _ _ hj)
  exact .trans _ _ _ (.rel _ _ (output_endOrig NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV
    rail TableOK ws0 listOne transportLabel coreOf chartL lab hws F hxa hne0))
    (.trans _ _ _ hjF (.symm _ _ (.rel _ _ (output_endOrig NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
      tabSteps tabV rail TableOK ws0 listOne transportLabel coreOf chartL lab hws F hyb hne1))))

end Passages

end SymPlGH.Record.Direct
