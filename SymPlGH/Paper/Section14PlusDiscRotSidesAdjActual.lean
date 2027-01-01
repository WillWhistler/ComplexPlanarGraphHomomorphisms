module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotAdj
public import SymPlGH.Paper.Section14PlusDiscRotSidesSrcActual

/-!
# The bands from the adjoints into the disc of the map of the form (Section 14.10, Lemma 14.47)

The adjoint of the inclusion of the wire of the target of a side is a local tensor whose legs are identities
(`RotAdjForm`, `rotAdjForm_of_sideSpec`): its only output is the letter `0` of its leaf `4`. Around any disc `F` of the
map of the form, the two adjoints `adjL (adjR F)` standing at the leaf `o` give the letters `rotAdjOuts` (the right
adjoint first), and each of them is joined to the matching source place of `F` with the move of that place
(`rotAdj_bands`). This is the band from the target of a side into the source of the map of the form, at the actual
disc, where the adjoints stand around the actual disc of the map of the form.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

section Form

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The shape of a present adjoint: its legs are identities, so its target is the letter of its leaf `4`. -/
def RotAdjForm (r : RotSide P) : Prop :=
  ∃ (a : Letter) (k : Fin P.R.signature.coupons), r.adj.tgt = [a] ∧
    r.adj.expr = .comp (.tensor (.identity (Cat.leafAddr ws (Cat.colourLetter r.side true), false))
        (.tensor (.identity (Cat.leafAddr ws (Cat.colourLetter r.side false), false))
          (.identity (Cat.emptyAddr ws, false))))
      (.comp (.occ k) (.tensor (.identity (Cat.leafAddr ws a, false)) (.identity (Cat.emptyAddr ws, false))))

/-- **The adjoint of a side of a map of a rotated form has identity legs.** -/
theorem rotAdjForm_of_sideSpec (K : RecordKit) {r : Record} {i tR tL j k : ℕ}
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) {ji ja : ℕ} (hja : 2 ≤ ja)
    {Yf uS uT : Word} {s : RotSide P}
    (h : SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT (some s)) :
    RotAdjForm Cat r.program s := by
  obtain ⟨a,b,N,x,z,-,-,-,-,-,-,-,hb,-,hz,rfl⟩ := h
  rw [PlusCatalogue.occAt, Option.map_eq_some_iff] at hz
  obtain ⟨k',-,rfl⟩ := hz
  have hl : ∀ (o : ℕ) (c : Letter), Record.discLeg Cat K r i ja o c = .identity (Cat.leafAddr r.program c, false) :=
    fun o c => discLeg_rotMap_other Cat K he (jj := ja) (o := o) (by omega) c
  refine ⟨(Cat.trW (WordNode.dualWord Yf) N, true), k', hb, ?_⟩
  simp only [hb, PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, colourPair, List.length_cons, List.length_nil, hl]

variable {Cat ws} {r : RotSide P}

local notation "𝑊" => Cat.plusProgram ws

theorem RotAdjForm.leaves (h : RotAdjForm Cat ws r) : leafCount r.adj.expr = 6 := by
  obtain ⟨a, k, -, he⟩ := h
  rw [he]; rfl

theorem RotAdjForm.out (h : RotAdjForm Cat ws r) (hl : Cat.Listed r.adj.tgt) (o : ℕ) :
    (runTgt (𝑊) r.adj.expr o).map Prod.fst = [(o + 4, 0)] := by
  obtain ⟨a, k, ht, he⟩ := h
  have ha : a ∈ Cat.letters := hl a (by simp [ht])
  simp [he, runTgt, lettersAt, portWordAt, Cat.word_leafAddr ws a ha, Cat.word_emptyAddr ws, leafCount]

theorem RotAdjForm.in_len (h : RotAdjForm Cat ws r) (o : ℕ) :
    (runTgt (𝑊) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat (some r)))) o).length =
      inLen (𝑊) r.adj.expr := by
  obtain ⟨a, k, -, he⟩ := h
  simp [he, runTgt, inLen, lettersAt, rotSideColours, colourPair, Section14Composite.leafPorts,
    PlusCatalogue.idPorts, portWordAt, Cat.word_emptyAddr ws]

end Form

/-! ## The bands -/

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {o i vb : ℕ} {F : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws
local notation "𝐰" => WireMove T code act inProgram outP X (𝑊) passes 1 c y
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term (plusKinds Cat ws) δ)

/-- **The outputs of the two adjoints** standing at the leaf `o`, the right adjoint first. -/
def rotAdjOuts (oR oL : Option (RotSide P)) (o : ℕ) : List (ℕ × ℕ) :=
  match oR, oL with
  | some _, some _ => [(o + 12, 0), (o + 6, 0)]
  | some _, none => [(o + 4, 0)]
  | none, some _ => [(o + 5, 0)]
  | none, none => []

theorem rotAdj_runTgt_idPorts_nil (o : ℕ) :
    (runTgt (𝑊) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws [])) o).length = 0 := by
  simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws]

/-- **The bands from the adjoints into the disc of the map of the form**: around any disc `F`, the output `j` of the
adjoints (`rotAdjOuts`) is joined to the source place `j` of `F` with the move of that place. -/
theorem rotAdj_bands (hact : ∀ t, act t 1 = 1)
    (hnil : outP (Cat.idPorts ws (Section14Composite.leafPorts Cat ws [])) = 1)
    {oR oL : Option (RotSide P)}
    (hp : PosAtL outP 1 c (𝐅 (adjL Cat oR oL (adjR Cat oR oL F))) o i vb l)
    (hR : ∀ r ∈ oR, RotAdjForm Cat ws r) (hL : ∀ s ∈ oL, RotAdjForm Cat ws s)
    (hRl : Cat.Listed (sideTgt oR)) (hLl : Cat.Listed (sideTgt oL)) :
    ∀ (j : ℕ) (e z : ℕ × ℕ), (rotAdjOuts oR oL o)[j]? = some e →
      ((runSrc (𝑊) (𝐅 F) (compressedBase (𝐅 (adjL Cat oR oL (adjR Cat oR oL F))) (inclPre oL ++ inclPre oR) o))[j]?).map
        Prod.fst = some z →
      𝐰 e z (movesPerm (srcMoves T code act inProgram outP X (𝑊) l (𝐅 F)
        (wireBaseV (𝐅 (adjL Cat oR oL (adjR Cat oR oL F))) (inclPre oL ++ inclPre oR) vb) y j)) := by
  have hfree : OccFree (Cat.idPorts ws (Section14Composite.leafPorts Cat ws [])) = true := occFree_idPorts Cat ws _
  have hw := PosAtL.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram)
    (X := X) (ws := 𝑊) (passes := passes) (y := y) hp
  intro j e z he hz
  rw [← List.getElem?_map] at hz
  cases oR with
  | none =>
    cases oL with
    | none => simp [rotAdjOuts] at he
    | some s =>
      have hs := hL s rfl
      rcases j with _ | j
      · simp only [rotAdjOuts, List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        simp only [adjL, adjR, Disc.term, Body.term, flatten] at hw hz ⊢
        simp only [inclPre, List.cons_append, List.nil_append, compressedBase, wireBaseV] at hz ⊢
        have hx : ((runTgt (𝑊) s.adj.expr (o + leafCount (Cat.idPorts ws (Section14Composite.leafPorts Cat ws
            (rotSideColours Cat none))))).map Prod.fst)[0]? = some (o + 5, 0) := by
          rw [hs.out hLl]; rfl
        have h0 : (runTgt (𝑊) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat none)))
            o).length = 0 := rotAdj_runTgt_idPorts_nil (Cat := Cat) (ws := ws) o
        have hz' : ((runSrc (𝑊) (𝐅 F) (o + leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws
            (rotSideColours Cat none))) s.adj.expr))).map Prod.fst)[(runTgt (𝑊) (Cat.idPorts ws
              (Section14Composite.leafPorts Cat ws (rotSideColours Cat none))) o).length + 0]? = some z := by
          rw [h0]; exact hz
        have hm := hw.rotIntoSecond hact hfree hnil hx hz'
        simpa only [h0, Nat.add_zero, Nat.zero_add] using hm
      · simp [rotAdjOuts] at he
  | some r =>
    have hr := hR r rfl
    cases oL with
    | none =>
      rcases j with _ | j
      · simp only [rotAdjOuts, List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        simp only [adjL, adjR, sideTgt, Disc.term, Body.term, flatten] at hw hz ⊢
        simp only [inclPre, List.cons_append, List.nil_append, compressedBase, wireBaseV] at hz ⊢
        have hx : ((runTgt (𝑊) r.adj.expr o).map Prod.fst)[0]? = some (o + 4, 0) := by
          rw [hr.out hRl]; rfl
        exact hw.rotIntoFirst hact hfree hnil hx hz
      · simp [rotAdjOuts] at he
    | some s =>
      have hs := hL s rfl
      have hlc : leafCount (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat (some r)))) = 2 :=
        rfl
      simp only [adjL, adjR, sideTgt, Disc.term, Body.term, flatten] at hw hz ⊢
      simp only [inclPre, List.cons_append, List.nil_append, compressedBase, wireBaseV] at hz ⊢
      rcases j with _ | _ | j
      · simp only [rotAdjOuts, List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        have hx : ((runTgt (𝑊) r.adj.expr (o + leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts
            Cat ws (rotSideColours Cat (some r)))) s.adj.expr))).map Prod.fst)[0]? = some (o + 12, 0) := by
          rw [hr.out hRl, leafCount, hlc, hs.leaves]; rfl
        exact hw.rotAdjRight hact hfree hnil hx hz
      · simp only [rotAdjOuts, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        have hx : ((runTgt (𝑊) s.adj.expr (o + leafCount (Cat.idPorts ws (Section14Composite.leafPorts
            Cat ws (rotSideColours Cat (some r)))))).map Prod.fst)[0]? = some (o + 6, 0) := by
          rw [hs.out hLl, hlc]; rfl
        have h1 : (runTgt (𝑊) r.adj.expr (o + leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts
            Cat ws (rotSideColours Cat (some r)))) s.adj.expr))).length = 1 := by
          have := congrArg List.length (hr.out hRl (o + leafCount (CExpr.tensor (Cat.idPorts ws
            (Section14Composite.leafPorts Cat ws (rotSideColours Cat (some r)))) s.adj.expr)))
          simpa using this
        obtain ⟨a, -, ht, -⟩ := hs
        have ha : a ∈ Cat.letters := hLl a (by simp [sideTgt, ht])
        have hj : 0 < inLen (𝑊) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws s.adj.tgt)) := by
          simp [ht, Section14Composite.leafPorts, PlusCatalogue.idPorts, inLen, portWordAt, Cat.word_leafAddr ws a ha]
        have hz' : ((runSrc (𝑊) (𝐅 F) (o + leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts
            Cat ws (rotSideColours Cat (some r)))) s.adj.expr) + leafCount (CExpr.tensor r.adj.expr
              (Cat.idPorts ws (Section14Composite.leafPorts Cat ws s.adj.tgt))))).map Prod.fst)[(runTgt (𝑊) r.adj.expr
                (o + leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts
                  Cat ws (rotSideColours Cat (some r)))) s.adj.expr))).length + 0]? = some z := by
          rw [h1]; exact hz
        have hm := hw.rotAdjLeft hact hfree hnil (occFree_idPorts Cat ws _) ((hR r rfl).in_len o)
          (fun b => (IsIdTree.idPorts Cat ws _).ends _ b) hj hx hz'
        simpa only [h1, Nat.add_zero, Nat.zero_add] using hm
      · simp [rotAdjOuts] at he

end SymPlGH.Paper.Section14Record
