module

public import SymPlGH.Paper.Section14PlusC1BandShape

/-!
# The rows of the cups of the bends and of the wraps by one band (Lemma 14.36)

The cup of a bend or of a wrap by one band of the disc with seams of a node comes from a cup of a node, from a block of
a cup placed in a front, or from a wrap of a rotation by the dual of one of its first items; the letter entries of the
disc (`Record.letterEs'`) carry its letters with their letters of `D⁺`. We list these cups as **rows**
(`Record.bandRows`, in parallel with `Record.letterEs'`), each a `CupRow` with the path of the cup in the term of the
disc, the leaf of its cup in `D⁺` and the letter of that cup of its first letter (`bandRow`): those of the disc and
those of its construction (C1).

* `bandInsR`: the rows after the cups of the blocks are placed, the new bends and the old rows at their moved paths;
* `BandCov`: an entry reads the letter `x` of `D⁺` as the letter number `u` of its cup;
* `bandInsR_ok`: the rows after the cups of the blocks are placed read their cups in the entries after the cups.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- **A row of a cup of a bend or of a wrap by one band**: the path `Q` of the cup, the leaf `oT` of its cup in `D⁺`
and the letter `st` of that cup of its first letter. -/
def bandRow (Q : List Step) (oT st : ℕ) : CupRow := (Q, 0, oT, 0, .cup 0 st)

/-- The letter of the cup of `D⁺` of the first letter of a row. -/
def bandSt (c : CupRow) : ℕ :=
  match c.2.2.2.2 with
  | .cup _ st => st
  | _ => 0

@[simp] theorem bandSt_bandRow (Q : List Step) (oT st : ℕ) : bandSt (bandRow Q oT st) = st := rfl

@[simp] theorem bandSt_pref (pre : List Step) (c : CupRow) : bandSt (pre ++ c.1, c.2) = bandSt c := rfl

/-- **An entry reads the letter `x` of `D⁺` as the letter number `u` of its cup**: a cup of `D⁺` at the leaf of the
entry covering the letter, or an entry of one letter taking it to the letter `2 u` of the cup. -/
def BandCov (e : LetterEntry) (x : ℕ × ℕ) (u : ℕ) : Prop :=
  (∃ len st, e.2.2.2 = (x.1, .cup len st) ∧ st ≤ x.2 ∧ x.2 < st + len ∧ x.2 - st = u) ∨
    e.2.2.2 = (x.1, .ext rotOneTag [x.2, 2 * u, 0])

theorem BandCov.isDisc {e : LetterEntry} {x : ℕ × ℕ} {u : ℕ} (h : BandCov e x u) : isDiscL e.2.2.2.2 = false := by
  rcases h with ⟨len, st, he, -⟩ | he <;> rw [he] <;> rfl

/-- **The letter of the entry at a letter it reads as the letter number `u` of its cup**: the letter `2 u` of the cup
at the leaf of the entry in the written-out disc, for every map of the parts read at their own that reads the entries
of one letter as `extMapOne`. -/
theorem BandCov.letterAt {P : PlusData} (ws : WordProgram) (c : CExpr P.R.signature)
    {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
    (hone : ∀ base oT args x, extMap base oT rotOneTag args x = extMapOne base oT rotOneTag args x)
    {e : LetterEntry} {x : ℕ × ℕ} {u : ℕ} (h : BandCov e x u) :
    letterAtEntry ws c extMap e x = some (compressedBase c (e.1 ++ e.2.2.1) 0 + 2 * u, 0) := by
  obtain ⟨pos, w, q, oT, kp⟩ := e
  rcases h with ⟨len, st, he, h1, h2, h3⟩ | he
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [letterAtEntry]
    rw [if_pos ⟨trivial, h1, h2⟩, h3]
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [letterAtEntry]
    rw [hone, extMapOne_eq]

/-! ## The rows after the cups of the blocks are placed -/

section Ins

variable {A : Type} (K : Kinds Letter A)

/-- **The rows after the cups of the blocks `Xs` are placed** at the position `n`: the new bend of the block number
`j` with the leaf and letter `kf j`, and the old rows at their paths moved by `Disc.insT`. -/
def bandInsR : Disc Letter A → ℕ → List Word → (ℕ → ℕ × ℕ) → List CupRow → List CupRow
  | _, _, [], _, cs => cs
  | d, n, X :: Xs, kf, cs =>
      bandInsR (d.insertCup K n X) (n + X.length) Xs (fun j => kf (j + 1))
        (bandRow (d.insNew K n X) (kf 0).1 (kf 0).2 :: cs.map fun c => (Disc.insT K d n X c.1, c.2))

variable {K}

/-- **A row reads its cup** in a disc `d` and entries `es`: the cup of `S` stands at its path, every letter of `S` is
read by an entry at that path, and the facts `Tp` of its leaf and letter hold. -/
def BandRowIn (Tp : ℕ → ℕ → Word → Prop) (d : Disc Letter A) (es : List LetterEntry) (c : CupRow) : Prop :=
  ∃ S, BCup d c.1 S ∧ (∀ u < S.length, ∃ e ∈ es, e.1 ++ e.2.2.1 = c.1 ∧ BandCov e (c.2.2.1, bandSt c + u) u) ∧
    Tp c.2.2.1 (bandSt c) S

/-- The construction (C1) version of `BandRowIn`. -/
def BandRowInB (Tp : ℕ → ℕ → Word → Prop) (b : Body Letter A) (es : List LetterEntry) (c : CupRow) : Prop :=
  ∃ S, BCupB b c.1 S ∧ (∀ u < S.length, ∃ e ∈ es, e.1 ++ e.2.2.1 = c.1 ∧ BandCov e (c.2.2.1, bandSt c + u) u) ∧
    Tp c.2.2.1 (bandSt c) S

/-- **A row after one cup is placed.** -/
theorem bandRowIn_insertCup {Tp : ℕ → ℕ → Word → Prop} {d : Disc Letter A} {es : List LetterEntry} {c : CupRow}
    (h : BandRowIn Tp d es c) (n : ℕ) (X : Word) (k : List Step × ℕ × LetterPart) :
    BandRowIn Tp (d.insertCup K n X) (insEL K isDiscL splitAtL cutAtL d n X k es) (Disc.insT K d n X c.1, c.2) := by
  obtain ⟨S, hS, hcov, hT⟩ := h
  obtain ⟨h1, -, h3⟩ := BCup.insertCup (K := K) hS n X
  refine ⟨S, h1, fun u hu => ?_, hT⟩
  obtain ⟨e, he, hp, hc⟩ := hcov u hu
  refine ⟨(Disc.insT K d n X (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2)),
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, ?_⟩), by simp [hp], hc⟩
  simp only [insEnt, hc.isDisc, Bool.false_eq_true, ite_false, hp, h3]
  exact List.mem_singleton_self _

/-- **The rows after the cups of the blocks are placed read their cups**, in the entries after the cups, the block
number `j` with the entry of its cup of `D⁺` at the leaf and letter `kf j`. -/
theorem bandInsR_ok {Tp : ℕ → ℕ → Word → Prop} : ∀ (d : Disc Letter A) (n : ℕ) (Xs : List Word) (kf : ℕ → ℕ × ℕ)
    (kfE : ℕ → List Step × ℕ × LetterPart) (cs : List CupRow) (es : List LetterEntry),
    (∀ j < Xs.length, kfE j = ([], (kf j).1, .cup (Xs.getD j []).length (kf j).2)) →
    (∀ j < Xs.length, Tp (kf j).1 (kf j).2 (Xs.getD j [])) →
    (∀ c ∈ cs, BandRowIn Tp d es c) →
    ∀ c ∈ bandInsR K d n Xs kf cs, BandRowIn Tp (d.insertCups K n Xs) (insCupsEL K isDiscL splitAtL cutAtL d n Xs kfE es) c
  | d, n, [], kf, kfE, cs, es, _, _, h => by simpa [bandInsR, Disc.insertCups, insCupsEL] using h
  | d, n, X :: Xs, kf, kfE, cs, es, hk, hT, h => by
      refine bandInsR_ok (d.insertCup K n X) (n + X.length) Xs (fun j => kf (j + 1)) (fun j => kfE (j + 1)) _ _
        (fun j hj => by simpa using hk (j + 1) (by simp; omega))
        (fun j hj => by simpa using hT (j + 1) (by simp; omega)) ?_
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · have hk0 := hk 0 (by simp)
        refine ⟨X, BCup.insertCup_new d n X, fun u hu => ?_, by simpa [bandRow, bandSt] using hT 0 (by simp)⟩
        refine ⟨(d.insNew K n X, X, kfE 0), List.mem_cons_self, by simp [bandRow, hk0], ?_⟩
        refine Or.inl ⟨X.length, (kf 0).2, by simp [hk0, bandRow], by simp [bandRow, bandSt], by simp [bandRow, bandSt]; omega, by simp [bandRow, bandSt]⟩
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        exact bandRowIn_insertCup (h c0 hc0) n X (kfE 0)

end Ins

/-! ## The rows of the nodes -/

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- The leaves and letters of the cups of `D⁺` of the blocks of a placed cup: the leaf of the cup of the node and the
letters before the block. -/
def placeKf (oc : ℕ) (Xs : List Word) (j : ℕ) : ℕ × ℕ := (oc, ((Xs.take j).map List.length).sum)

open Classical in
/-- **The rows of the node `i` whose expansion stands at the leaf `o` of `D⁺`**: those of its disc and those of its
construction (C1), in parallel with `Record.letterEs'`. -/
def Record.bandRows (i o : ℕ) : List CupRow × List CupRow :=
  if hi : i < r.exprs.length then
    let sub : (a : ℕ) → List Step → List CupRow × List CupRow := fun a p =>
      if h : a < i then Record.bandRows a (Record.childOff Cat K r i p o) else ([], [])
    let disc : List CupRow → List CupRow × List CupRow := fun E => (E, cupPrefR [Step.tens_l] E)
    match r.exprs[i] with
    | .cup _ => disc [bandRow [] o 0]
    | .juxt a b =>
        (cupPrefR [Step.tens_l] (sub a [Step.tens_l]).1 ++ cupPrefR [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1,
          (sub a [Step.tens_l]).2 ++
            cupPrefR (tensRs (((Record.envParts' Cat leg cands K r i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2)
    | .mtensor a b =>
        (cupPrefR [Step.tens_l] (sub a [Step.tens_l]).1 ++ cupPrefR [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1,
          (sub a [Step.tens_l]).2 ++
            cupPrefR (tensRs (((Record.envParts' Cat leg cands K r i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2)
    | .placeCup p a n =>
        match (r.exprLegs K a).bind fun la => splitItems r.program n la.2,
            (Record.envParts' Cat leg cands K r i a).disc with
        | some c, some da =>
            disc (bandInsR (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
              (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
              (placeKf (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o)
                (cupBlocks Cat r.program p (Record.gapPlan Cat K r)))
              (sub a [Step.compL]).1)
        | _, _ => ([], [])
    | .rotate a k =>
        match (r.exprLegs K a).bind fun la => splitItems r.program k la.2 with
        | some c => disc (cupPrefR (rotatePath c.1.length) (sub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 ++
            (List.range c.1.length).map fun t => bandRow (rotatePath t ++ [Step.compL, Step.tens_r]) (o + 2 * t) 0)
        | none => ([], [])
    | .close a n p =>
        match (r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
            (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d) with
        | some _ => disc (cupPrefR [Step.compL] (sub a [Step.compL]).1)
        | none => ([], [])
    | .apply m _ => disc (cupPrefR [Step.compR] (sub m [Step.compR]).2)
    | .mcomp a b =>
        disc (match (Record.envParts' Cat leg cands K r i a).disc, (Record.envParts' Cat leg cands K r i b).port,
            (r.exprLegs K b).map Prod.snd with
          | some Δ, some t, some T =>
              if t.atoms = 0 ∧ GapsOK Cat r.program Δ T then (sub a [Step.compL]).1
              else cupPrefR [Step.compR] (sub b [Step.compR]).2
          | _, _, _ => cupPrefR [Step.compR] (sub b [Step.compR]).2)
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
                        disc (cupPrefR (rotInnerPath oR oL ss (rotPorts Cat r.program cJ.1).length)
                          (sub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1)
                    | none => ([], [])
                | _, _ => ([], [])
            | _, _, _, _, _ => ([], [])
        | _, _, _ => ([], [])
    | _ => ([], [])
  else ([], [])
termination_by i
decreasing_by assumption

/-- **The facts of `D⁺` of a row**: for a string `S` that is not empty, the leaf `oT` of `D⁺` is a cup of a node of the
program whose letter number `st + u` is the letter `u` of `S`, for every letter `u` of `S`. -/
def BandT (oT st : ℕ) (S : Word) : Prop :=
  S ≠ [] → ∃ w b, (oT, CExpr.cup (w, b)) ∈ leavesFrom (Record.plusD Cat K r) 0 ∧ w < Cat.n0 r.program ∧
    ∀ u < S.length, (portWordAt (Cat.plusProgram r.program) (w, b))[st + u]? = S[u]?

/-- **The rows of the node `i` standing at the leaf `o` read their cups** in its disc and its construction (C1), with
the facts of `D⁺`. -/
def Record.BandSoundAt (i o : ℕ) : Prop :=
  WrapNodeAt Cat K r i o →
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ c ∈ (Record.bandRows Cat K r leg cands i o).1,
        BandRowIn (BandT Cat K r) Δ (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) i o).1 c) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      ∀ c ∈ (Record.bandRows Cat K r leg cands i o).2,
        BandRowInB (BandT Cat K r) b (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) i o).2.1 c)

end SymPlGH.Paper.Section14Composite
