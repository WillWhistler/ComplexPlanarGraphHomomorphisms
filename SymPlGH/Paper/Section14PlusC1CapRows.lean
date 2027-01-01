module

public import SymPlGH.Paper.Section14PlusC1CapCup
public import SymPlGH.Paper.Section14PlusC1BandRows

/-!
# The rows of the parts of the pairings (Lemma 14.36)

The part of a pairing of the disc with seams of a node comes from a closing (the cap of the port it closes), from a
rotation or from the map of a rotated form (the nested caps of the ports it rotates); the letter entries of the disc
(`Record.letterEs'`) read its letters as the letters of the cap or caps of `D⁺`. We list these parts as **rows**
(`Record.capRows`, in parallel with `Record.letterEs'`): the path of the part in the term of the disc, the leaf of the
cap or of the first leaf of the nested caps in `D⁺`, and the ports of the nested caps (`none` at a closing). The rows
of the disc and of its construction (C1) are kept apart, as for the entries.

* `CapCov`: the entries at the path of a row read every letter of the cap or of the nested caps of `D⁺` as the letter
  of the part of the pairing there;
* `capInsR_ok`: the rows after the cups of the blocks are placed read their parts in the entries after the cups.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- **A row of the part of a pairing**: its path, the leaf in `D⁺` of the cap (a closing) or of the first leaf of the
nested caps, and the ports of the nested caps (`none` at a closing). -/
abbrev CapRow : Type := List Step × ℕ × Option (List (ℕ × Bool))

/-- Rows under a prefix of steps. -/
def capPrefR (pre : List Step) (cs : List CapRow) : List CapRow := cs.map fun c => (pre ++ c.1, c.2)

/-- Rows moved by the cups of the blocks placed one after the other. -/
def capInsR {W A : Type} (K : Kinds W A) (d : Disc W A) (n : ℕ) (Xs : List (List W)) (cs : List CapRow) :
    List CapRow := cs.map fun c => (insTChain K d n Xs c.1, c.2)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The entries read the letters of a row as the letters of the part of the pairing `pp`**: at a closing the part is
the cap of a port `(w, true)`, every letter `j` of the cap at the leaf of the row read by an entry of one letter at the
path of the row as the letter `j` of the part; at nested caps of ports `ps` the part is the nested caps of the leaf
ports of their letters, every letter of the caps in the slot `g` read as the letter `0` of the cap of the slot `g`. -/
def CapCov (c : CapRow) (pp : Piece P) (es : List LetterEntry) : Prop :=
  match c.2.2 with
  | none => ∃ w, pp.expr = .cap (w, true) ∧ ∀ j < (portWordAt (Cat.plusProgram ws) (w, true)).length,
      ∃ e ∈ es, e.1 ++ e.2.2.1 = c.1 ∧ e.2.2.2 = (c.2.1, .ext rotOneTag [j, 0, j])
  | some ps => pp.expr = Cat.capPorts ws (leafPorts Cat ws (Cat.pws ws ps)) ∧
      ∀ x g, capGroupIndex (portLens (Cat.plusProgram ws) ps) c.2.1 x = some g →
        ∃ e ∈ es, e.1 ++ e.2.2.1 = c.1 ∧
          e.2.2.2 = (x.1, .ext rotOneTag [x.2, capSlotBase Cat ws (leafPorts Cat ws (Cat.pws ws ps)) g, 0])

/-- A row reads a part of a pairing at its path of the disc `d`, in the entries `es`, with the facts `Tp` of `D⁺`. -/
def CapRowIn (Tp : ℕ → Option (List (ℕ × Bool)) → Piece P → Prop) (d : Disc Letter (Piece P))
    (es : List LetterEntry) (c : CapRow) : Prop :=
  ∃ pp, PCap d c.1 pp ∧ CapCov Cat ws c pp es ∧ Tp c.2.1 c.2.2 pp

/-- The construction (C1) version of `CapRowIn`. -/
def CapRowInB (Tp : ℕ → Option (List (ℕ × Bool)) → Piece P → Prop) (b : Body Letter (Piece P))
    (es : List LetterEntry) (c : CapRow) : Prop :=
  ∃ pp, PCapB b c.1 pp ∧ CapCov Cat ws c pp es ∧ Tp c.2.1 c.2.2 pp

variable {Cat ws}

/-! ## The rows after the cups of the blocks are placed -/

section Ins

variable (K : Kinds Letter (Piece P))

/-- **The cover of a row after one cup is placed**, its path moved by `Disc.insT`, where no split identity reaches the
path. -/
theorem capCov_insertCup {c : CapRow} {pp : Piece P} {es : List LetterEntry} (d : Disc Letter (Piece P)) (n : ℕ)
    (X : Word) (k : List Step × ℕ × LetterPart) (hid : Disc.insId K d n X c.1 = none)
    (h : CapCov Cat ws c pp es) :
    CapCov Cat ws (Disc.insT K d n X c.1, c.2) pp (insEL K isDiscL splitAtL cutAtL d n X k es) := by
  have key : ∀ e ∈ es, e.1 ++ e.2.2.1 = c.1 → (∃ args, e.2.2.2.2 = .ext rotOneTag args) →
      (Disc.insT K d n X c.1, e.2.1, (([] : List Step), e.2.2.2)) ∈ insEL K isDiscL splitAtL cutAtL d n X k es := by
    intro e he hp ⟨args, hk⟩
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, ?_⟩)
    simp only [insEnt, hk, isDiscL, Bool.false_eq_true, ite_false, hp, hid]
    exact List.mem_singleton_self _
  unfold CapCov at h ⊢
  rcases hc : c.2.2 with _ | ps <;> rw [hc] at h <;> simp only
  · obtain ⟨w, hw, hj⟩ := h
    refine ⟨w, hw, fun j hj' => ?_⟩
    obtain ⟨e, he, hp, hk⟩ := hj j hj'
    exact ⟨_, key e he hp ⟨_, by rw [hk]⟩, by simp, hk⟩
  · obtain ⟨hw, hj⟩ := h
    refine ⟨hw, fun x g hx => ?_⟩
    obtain ⟨e, he, hp, hk⟩ := hj x g hx
    exact ⟨_, key e he hp ⟨_, by rw [hk]⟩, by simp, hk⟩

variable {K}

/-- **A row after one cup is placed.** -/
theorem capRowIn_insertCup {Tp : ℕ → Option (List (ℕ × Bool)) → Piece P → Prop} {d : Disc Letter (Piece P)}
    {es : List LetterEntry} {c : CapRow}
    (h : CapRowIn Cat ws Tp d es c) (n : ℕ) (X : Word) (k : List Step × ℕ × LetterPart) :
    CapRowIn Cat ws Tp (d.insertCup K n X) (insEL K isDiscL splitAtL cutAtL d n X k es)
      (Disc.insT K d n X c.1, c.2) := by
  obtain ⟨pp, hS, hcov, hT⟩ := h
  obtain ⟨h1, -, h3⟩ := PCap.insertCup (K := K) hS n X
  exact ⟨pp, h1, capCov_insertCup K d n X k h3 hcov, hT⟩

/-- **The rows after the cups of the blocks are placed read their parts**, in the entries after the cups. -/
theorem capInsR_ok {Tp : ℕ → Option (List (ℕ × Bool)) → Piece P → Prop} :
    ∀ (d : Disc Letter (Piece P)) (n : ℕ) (Xs : List Word)
    (kfE : ℕ → List Step × ℕ × LetterPart) (cs : List CapRow) (es : List LetterEntry),
    (∀ c ∈ cs, CapRowIn Cat ws Tp d es c) →
    ∀ c ∈ capInsR K d n Xs cs,
      CapRowIn Cat ws Tp (d.insertCups K n Xs) (insCupsEL K isDiscL splitAtL cutAtL d n Xs kfE es) c
  | d, n, [], kfE, cs, es, h => by
      intro c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      simpa [capInsR, insTChain, Disc.insertCups, insCupsEL] using h c0 hc0
  | d, n, X :: Xs, kfE, cs, es, h => by
      intro c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      have := capInsR_ok (d.insertCup K n X) (n + X.length) Xs (fun j => kfE (j + 1))
        (cs.map fun c => (Disc.insT K d n X c.1, c.2)) _
        (fun c hc => by
          obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc
          exact capRowIn_insertCup (h c1 hc1) n X (kfE 0))
        (insTChain K (d.insertCup K n X) (n + X.length) Xs (Disc.insT K d n X c0.1), c0.2)
        (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨c0, hc0, rfl⟩, rfl⟩)
      simpa [insTChain, Disc.insertCups, insCupsEL] using this

end Ins

/-! ## The rows of the nodes -/

variable (Cat) (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

open Classical in
/-- **The rows of the node `i` whose expansion stands at the leaf `o` of `D⁺`**: those of its disc and those of its
construction (C1), in parallel with `Record.letterEs'`. -/
def Record.capRows (i o : ℕ) : List CapRow × List CapRow :=
  if hi : i < r.exprs.length then
    let sub : (a : ℕ) → List Step → List CapRow × List CapRow := fun a p =>
      if h : a < i then Record.capRows a (Record.childOff Cat K r i p o) else ([], [])
    let disc : List CapRow → List CapRow × List CapRow := fun E => (E, capPrefR [Step.tens_l] E)
    match r.exprs[i] with
    | .juxt a b =>
        (capPrefR [Step.tens_l] (sub a [Step.tens_l]).1 ++ capPrefR [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1,
          (sub a [Step.tens_l]).2 ++
            capPrefR (tensRs (((Record.envParts' Cat leg cands K r i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2)
    | .mtensor a b =>
        (capPrefR [Step.tens_l] (sub a [Step.tens_l]).1 ++ capPrefR [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1,
          (sub a [Step.tens_l]).2 ++
            capPrefR (tensRs (((Record.envParts' Cat leg cands K r i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2)
    | .placeCup p a n =>
        match (r.exprLegs K a).bind fun la => splitItems r.program n la.2,
            (Record.envParts' Cat leg cands K r i a).disc with
        | some c, some da =>
            disc (capInsR (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
              (cupBlocks Cat r.program p (Record.gapPlan Cat K r)) (sub a [Step.compL]).1)
        | _, _ => ([], [])
    | .rotate a k =>
        match (r.exprLegs K a).bind fun la => splitItems r.program k la.2 with
        | some c =>
          disc (capPrefR (rotatePath c.1.length) (sub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 ++
            [(pairPartSteps, Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_l] o,
              some (Cat.ports r.program c.1))])
        | none => ([], [])
    | .close a n p =>
        match (r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
            (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d) with
        | some _ => disc (capPrefR [Step.compL] (sub a [Step.compL]).1 ++
            [(pairPartSteps, Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o, none)])
        | none => ([], [])
    | .apply m _ => disc (capPrefR [Step.compR] (sub m [Step.compR]).2)
    | .mcomp a b =>
        disc (match (Record.envParts' Cat leg cands K r i a).disc, (Record.envParts' Cat leg cands K r i b).port,
            (r.exprLegs K b).map Prod.snd with
          | some Δ, some t, some T =>
              if t.atoms = 0 ∧ GapsOK Cat r.program Δ T then (sub a [Step.compL]).1
              else capPrefR [Step.compR] (sub b [Step.compR]).2
          | _, _, _ => capPrefR [Step.compR] (sub b [Step.compR]).2)
    | .scalar _ a => sub a []
    | .rotMap tR tL j k =>
        match r.exprLegs K tR, r.exprLegs K tL, r.exprLegs K j with
        | some lR, some lL, some lJ =>
            match splitItems r.program k lJ.2, splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1,
                splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1, splitItems r.program k lL.2,
                splitItems r.program k lR.2 with
            | some cJ, some cR, some cL, some cLt, some cRt =>
                match rotSidePieces Cat r.program leg K i 0 3
                    (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
                    (itemsWord r.program cR.1) (itemsWord r.program cRt.2),
                  rotSidePieces Cat r.program leg K i 1 2
                    (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
                    (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with
                | some oR, some oL =>
                    match seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
                        ((rotPorts Cat r.program cJ.1).length - 1) with
                    | some ss =>
                        disc (capPrefR (rotInnerPath oR oL ss (rotPorts Cat r.program cJ.1).length)
                          (sub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 ++
                          [(pairPartSteps,
                            Record.childOff Cat K r i [Step.compR, Step.compR, Step.compR, Step.tens_l] o,
                            some (Cat.ports r.program cJ.1))])
                    | none => ([], [])
                | _, _ => ([], [])
            | _, _, _, _, _ => ([], [])
        | _, _, _ => ([], [])
    | _ => ([], [])
  else ([], [])
termination_by i
decreasing_by assumption

end SymPlGH.Paper.Section14Composite
