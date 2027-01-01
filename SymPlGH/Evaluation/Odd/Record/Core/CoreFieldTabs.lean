module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreFieldProgs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreOutputClassesRoute

/-!
# The tables of the pieces of the leaves and of the local composites at the codes

Lemmas 14.36 and 14.37.

The pieces of a leaf and of a local composite at the codes of the values of a reading are read off finite data: the
shape of the reading, the right lift and the twist, the column, and a key of the node. They are fixed finite tables
(`keyedTabProgram`, `keyedTabProgram_run`) at:

* the output classes of a leaf: the permutation of its output word (`coreOutT` reads the node only through it,
  `coreOutT_eq_at`; `outTabProgram`, `outTabProgram_run`);
* the supports and the directions of a leaf: its shape key and its number of variables, the entry of the leaf at the
  key functions `expK`, `coordsK` (`corePTL_eq_keyVal`) and the top labels at a key function `topK` (`leafSupTabP`,
  `leafDirTabP` with their run lemmas);
* the pairs of a local composite: the key of its first arm, a table coupon (`coreLTL_table_tab`), and the permutations
  of the output words of its two arms (`locSupTabP`, `locDirTabP` with their run lemmas).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion OExpr WordProgram Word portWordAt liftBits finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

/-! ## Fixed finite tables at a key and finite data -/

section Keyed

variable {I : Type} {eI : BitEncoding I} {K Z V : Type} [BEq K] [LawfulBEq K] [Fintype Z] [DecidableEq Z]
  (eK : BitEncoding K) (eZ : BitEncoding Z) (eV : BitEncoding V)

/-- **A fixed finite table at a key and finite data**: the value `F k z` at a listed key `k` and every `z`. -/
def keyedTabProgram (keys : List K) (F : K → Z → V) (dflt : V) (kP : Program I K eI eK) (zP : Program I Z eI eZ) :
    Program I V eI eV :=
  (fixedFiniteValueTableProgram (prodBitEncoding eK eZ) eV
      (keys.flatMap fun k => (Finset.univ : Finset Z).toList.map fun z => (k, z)) (fun p => F p.1 p.2) dflt).comp
    (kP.fanout zP)

/-- The keyed table program reads the table. -/
theorem keyedTabProgram_run (keys : List K) (F : K → Z → V) (dflt : V) (kP : Program I K eI eK) (zP : Program I Z eI eZ)
    (i : I) (hk : kP.run i ∈ keys) : (keyedTabProgram eK eZ eV keys F dflt kP zP).run i = F (kP.run i) (zP.run i) := by
  rw [keyedTabProgram, Program.comp_run, Program.fanout_run]
  refine fixedFiniteValueTableProgram_mem _ _ _ _ _ _ ?_
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  exact ⟨_, hk, _, rfl⟩

end Keyed

/-! ## The output classes of the leaves -/

section Out

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ} {H : Type}
  [Group H] [Fintype H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {d : ℕ} (VC : WordClasses T M)

/-- **The output class of a leaf at a value at the permutation of its output word** and a right lift. -/
def coreOutTAt (p ρ : H) (a : CoreValue readers d) (col : Fin M.blocks) : Option (Fin VC.classes) :=
  (M.leftOf (T.selWord readers hreaders a.2.2 (permLift p ρ)) col).bind (VC.classOf (permLift p ρ))

omit [Fintype H] in
/-- The table of the output classes of a leaf reads the node only through the permutation of its output word. -/
theorem coreOutT_eq_at {S : CouponSignature n} {N q : ℕ}
    (Wk : CoreWalk R S H d (T.moveSel readers hreaders) (Fin N → Fin q))
    (c : CExpr S) (off : ℕ) (ρ : H) (a : CoreValue readers d) (col : Fin M.blocks) :
    coreOutT T readers hreaders VC Wk c off ρ a col = coreOutTAt T readers hreaders VC (Wk.outP c) ρ a col := rfl

variable {Kmax Omax : ℕ} {I : Type} {eI : BitEncoding I} (ok : H → Fin M.blocks → Prop)

/-- **The pieces of the output classes of a leaf at the codes, as a program**: at the shape of the reading, the
permutation of the output word of the node, the right lift, the column and the class. -/
def outTabProgram (ξP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax)))
    (pP ρP : Program I H eI (liftBits H)) (colP : Program I (Fin M.blocks) eI (finBitEncoding M.blocks))
    (KP : Program I (Fin VC.classes) eI (finBitEncoding VC.classes)) :
    Program I (List (List ℕ)) eI (listBitEncoding (listBitEncoding NB)) :=
  (ofFiniteDomain (prodBitEncoding (finTypeBits (CoreShape Kmax Omax)) (prodBitEncoding (liftBits H)
      (prodBitEncoding (liftBits H) (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding VC.classes))))) _
      fun z : CoreShape Kmax Omax × H × H × Fin M.blocks × Fin VC.classes =>
        coreLeafOutOf (ok z.2.2.1 z.2.2.2.1) (shapeValues readers d z.1) (valueCode readers d z.1)
          (fun a => coreOutTAt T readers hreaders VC z.2.1 z.2.2.1 a z.2.2.2.1) z.2.2.2.2).comp
    (ξP.fanout (pP.fanout (ρP.fanout (colP.fanout KP))))

/-- **The table of the output classes of a leaf reads its pieces at the codes** when the permutation program reads
the permutation of the output word of the node. -/
theorem outTabProgram_run {S : CouponSignature n} {N q : ℕ}
    (Wk : CoreWalk R S H d (T.moveSel readers hreaders) (Fin N → Fin q))
    (ξP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax)))
    (pP ρP : Program I H eI (liftBits H)) (colP : Program I (Fin M.blocks) eI (finBitEncoding M.blocks))
    (KP : Program I (Fin VC.classes) eI (finBitEncoding VC.classes)) (i : I) (c : CExpr S) (off : ℕ)
    (hp : pP.run i = Wk.outP c) :
    (outTabProgram (d := d) T readers hreaders VC ok ξP pP ρP colP KP).run i =
      coreLeafOutOf (ok (ρP.run i) (colP.run i)) (shapeValues readers d (ξP.run i))
        (valueCode readers d (ξP.run i))
        (fun a => coreOutT T readers hreaders VC Wk c off (ρP.run i) a (colP.run i)) (KP.run i) := by
  simp only [outTabProgram, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, hp, coreOutT_eq_at]

end Out

/-! ## The supports and the directions of the leaves -/

section Leaf

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {R₀ : RecordDatum L} {H : Type} [Group H]
  {readers : Fin R₀.letters → ℕ} {d : ℕ} (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
  (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ) (P : ProbeTables M hsize Λ val)
  (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr R₀.signature u v) × List ℕ))
  (coordsK : List CToken × List (Word × Word) → List ℕ) (twistOf : ℕ → RT.Perms)

omit [Group H] in
/-- **The table of the leaves at a value is the entry at the key functions at its shape key** (Lemma 14.37), when the
key functions give the expansion and the coordinates of the word nodes of the leaf at its shape key. -/
theorem corePTL_eq_keyVal (c : CExpr R₀.signature)
    (hexp : expK (shapeKey ws c) = CExpr.expandVars X ws c) (hco : coordsK (shapeKey ws c) = wordCoords ws X wp c)
    (off : ℕ) (ρ s : H) (a : CoreValue readers d) (col : Fin M.blocks) :
    corePTL code hrL ws wp P X wt Cons prowL twistOf c off ρ s a col =
      leafKeyValU code hrL P wt Cons prowL expK coordsK (shapeKey ws c) (a.1.take (nVars c)) (a.1.drop (nVars c)) ρ
        (twistOf a.2.1) s a.2.2 col := by
  unfold corePTL leafKeyTL leafKeyValU
  rw [hexp, hco]

/-- The entry of a leaf at a key, a number of variables, a right lift, a twist, a value and a column. -/
def leafEntK (k : (List CToken × List (Word × Word)) × ℕ) (ρ s : H) (a : CoreValue readers d)
    (col : Fin M.blocks) : P.Entry :=
  leafKeyValU code hrL P wt Cons prowL expK coordsK k.1 (a.1.take k.2) (a.1.drop k.2) ρ (twistOf a.2.1) s a.2.2 col

end Leaf

section LeafTabs

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {R₀ : RecordDatum L} {H : Type} [Group H]
  [Fintype H] [DecidableEq H] {readers : Fin R₀.letters → ℕ} {d : ℕ}
  (P : ProbeTables M hsize Λ val) (cw : RT.Perms ↪ Fin d)
  (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr R₀.signature u v) × List ℕ))
  (coordsK : List CToken × List (Word × Word) → List ℕ) (twistOf : ℕ → RT.Perms)
  (topK : List CToken × List (Word × Word) → List (Fin d) → H → RT.Perms)
  (ok : H → Fin M.blocks → Prop) (keys : List ((List CToken × List (Word × Word)) × ℕ)) {Kmax Omax : ℕ}
  {I : Type} {eI : BitEncoding I} {eK : BitEncoding ((List CToken × List (Word × Word)) × ℕ)}
  (kP : Program I ((List CToken × List (Word × Word)) × ℕ) eI eK)
  (ξP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax))) (ρP σP : Program I H eI (liftBits H))
  (colP : Program I (Fin M.blocks) eI (finBitEncoding M.blocks))

/-- The pieces of the supports of a leaf (`leafSupOf`) at a probe table. -/
def leafSupRaw (P : ProbeTables M hsize Λ val) {α : Type} (okc : Prop) (vals : List α) (idx : α → ℕ)
    (leafT : α → P.Entry) : List (List ℕ) :=
  open Classical in if okc then (vals.filter fun a => entryIsNZ (leafT a)).map fun a => [idx a] else []

/-- The pieces of a direction of a leaf (`leafDirOf`) at a probe table. -/
def leafDirRaw (P : ProbeTables M hsize Λ val) {α : Type} (okc : Prop) (vals : List α) (idx : α → ℕ)
    (leafT : α → P.Entry) (leafTop leafTw : α → RT.Perms) (i : Fin (coreDirN P)) : List (List ℕ) :=
  open Classical in
  if okc then (vals.filter fun a => entryRepIs (leafT a) ((coreDirCode P).symm i).1 &&
      decide (leafTop a = ((coreDirCode P).symm i).2.1) && decide (leafTw a = ((coreDirCode P).symm i).2.2)).map
    fun a => [idx a] else []

/-- **The pieces of the supports of a leaf at the codes, as a program** (Lemma 14.36): a fixed table at the shape
key and the number of variables of the leaf, the shape of the reading, the right lift, the twist and the column. -/
def leafSupTabP : Program I (List (List ℕ)) eI (listBitEncoding (listBitEncoding NB)) :=
  keyedTabProgram eK (prodBitEncoding (finTypeBits (CoreShape Kmax Omax)) (prodBitEncoding (liftBits H)
      (prodBitEncoding (liftBits H) (finBitEncoding M.blocks)))) _ keys
    (fun k z => leafSupRaw P (ok z.2.1 z.2.2.2) (shapeValues readers d z.1) (valueCode readers d z.1)
      fun a => leafEntK code hrL P wt Cons prowL expK coordsK twistOf k z.2.1 z.2.2.1 a z.2.2.2)
    [] kP (ξP.fanout (ρP.fanout (σP.fanout colP)))

/-- **The pieces of the directions of a leaf at the codes, as a program** (Lemma 14.36): the table of the
supports with the top labels at the key function `topK` and the label of the direction. -/
def leafDirTabP (kP' : Program I (Fin (coreDirN P)) eI (finBitEncoding (coreDirN P))) :
    Program I (List (List ℕ)) eI (listBitEncoding (listBitEncoding NB)) :=
  keyedTabProgram eK (prodBitEncoding (finTypeBits (CoreShape Kmax Omax)) (prodBitEncoding (liftBits H)
      (prodBitEncoding (liftBits H) (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding (coreDirN P)))))) _
    keys
    (fun k z => leafDirRaw P (ok z.2.1 z.2.2.2.1) (shapeValues readers d z.1) (valueCode readers d z.1)
      (fun a => leafEntK code hrL P wt Cons prowL expK coordsK twistOf k z.2.1 z.2.2.1 a z.2.2.2.1)
      (fun a => topK k.1 (a.1.take k.2) z.2.1) (fun a => coreTwistOf cw a.2.1) z.2.2.2.2)
    [] kP (ξP.fanout (ρP.fanout (σP.fanout (colP.fanout kP'))))

end LeafTabs

section LeafRuns

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {R₀ : RecordDatum L} {H : Type} [Group H]
  [Fintype H] [DecidableEq H] {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {mv : RT.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {N q : ℕ} (Wk : CoreWalk RT R₀.signature H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr R₀.signature u v) × List ℕ))
  (coordsK : List CToken × List (Word × Word) → List ℕ) (twistOf : ℕ → RT.Perms)
  (topK : List CToken × List (Word × Word) → List (Fin d) → H → RT.Perms)
  (ok : H → Fin M.blocks → Prop) (keys : List ((List CToken × List (Word × Word)) × ℕ)) {Kmax Omax : ℕ}
  {I : Type} {eI : BitEncoding I} {eK : BitEncoding ((List CToken × List (Word × Word)) × ℕ)}
  (kP : Program I ((List CToken × List (Word × Word)) × ℕ) eI eK)
  (ξP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax))) (ρP σP : Program I H eI (liftBits H))
  (colP : Program I (Fin M.blocks) eI (finBitEncoding M.blocks))

omit [Group H] [Fintype H] [DecidableEq H] in
/-- The leaf supports equal their raw form. -/
theorem leafSupOf_eq_raw {α : Type} (okc : Prop) (vals : List α) (idx : α → ℕ) (leafT : α → Ev.P.Entry) :
    leafSupOf Wk Ev okc vals idx leafT = leafSupRaw Ev.P okc vals idx leafT := rfl

omit [Group H] [Fintype H] [DecidableEq H] in
/-- The leaf directions equal their raw form. -/
theorem leafDirOf_eq_raw {α : Type} (okc : Prop) (vals : List α) (idx : α → ℕ) (leafT : α → Ev.P.Entry)
    (leafTop leafTw : α → RT.Perms) (i : Fin (coreDirN Ev.P)) :
    leafDirOf Wk Ev okc vals idx leafT leafTop leafTw i = leafDirRaw Ev.P okc vals idx leafT leafTop leafTw i := rfl

set_option linter.unusedSectionVars false in
/-- **The table of the supports of a leaf reads its pieces at the codes** (Lemmas 14.36 and 14.37): when the
key program reads the listed shape key and number of variables of the leaf and the key functions give its expansion
and the coordinates of its word nodes. -/
theorem leafSupTabP_run (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ) (X : CompressedExpansion R₀.signature)
    (c : CExpr R₀.signature) (off : ℕ) (i : I) (hk : kP.run i = (shapeKey ws c, nVars c))
    (hmem : (shapeKey ws c, nVars c) ∈ keys)
    (hexp : expK (shapeKey ws c) = CExpr.expandVars X ws c) (hco : coordsK (shapeKey ws c) = wordCoords ws X wp c) :
    (leafSupTabP Ev.P code hrL wt Cons prowL expK coordsK twistOf ok keys kP ξP ρP σP colP).run i =
      leafSupOf Wk Ev (ok (ρP.run i) (colP.run i)) (shapeValues readers d (ξP.run i)) (valueCode readers d (ξP.run i))
        fun a => corePTL code hrL ws wp Ev.P X wt Cons prowL twistOf c off (ρP.run i) (σP.run i) a (colP.run i) := by
  rw [leafSupTabP, leafSupOf_eq_raw, keyedTabProgram_run _ _ _ _ _ _ _ _ i (hk ▸ hmem), hk]
  simp only [Program.fanout_run]
  congr 1
  funext a
  rw [corePTL_eq_keyVal code hrL ws wp Ev.P X wt Cons prowL expK coordsK twistOf c hexp hco]
  rfl

/-- **The table of the directions of a leaf reads its pieces at the codes** (Lemma 14.36), when moreover the
key function `topK` gives the top labels of the leaf at its shape key. -/
theorem leafDirTabP_run (kP' : Program I (Fin (coreDirN Ev.P)) eI (finBitEncoding (coreDirN Ev.P)))
    (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ) (X : CompressedExpansion R₀.signature)
    (c : CExpr R₀.signature) (off : ℕ) (i : I) (hk : kP.run i = (shapeKey ws c, nVars c))
    (hmem : (shapeKey ws c, nVars c) ∈ keys)
    (hexp : expK (shapeKey ws c) = CExpr.expandVars X ws c) (hco : coordsK (shapeKey ws c) = wordCoords ws X wp c)
    (htop : ∀ y ρ, topCL Wk.code Wk.act Wk.inProgram Wk.outP c y ρ = topK (shapeKey ws c) y ρ) :
    (leafDirTabP Ev.P Wk.code code hrL wt Cons prowL expK coordsK twistOf topK ok keys kP ξP ρP σP colP kP').run i =
      leafDirOf Wk Ev (ok (ρP.run i) (colP.run i)) (shapeValues readers d (ξP.run i)) (valueCode readers d (ξP.run i))
        (fun a => corePTL code hrL ws wp Ev.P X wt Cons prowL twistOf c off (ρP.run i) (σP.run i) a (colP.run i))
        (coreLeafTop readers d Wk c (ρP.run i)) (fun a => coreTwistOf Wk.code a.2.1) (kP'.run i) := by
  rw [leafDirTabP, leafDirOf_eq_raw, keyedTabProgram_run _ _ _ _ _ _ _ _ i (hk ▸ hmem), hk]
  simp only [Program.fanout_run]
  congr 1
  · funext a
    rw [corePTL_eq_keyVal code hrL ws wp Ev.P X wt Cons prowL expK coordsK twistOf c hexp hco]
    rfl
  · funext a
    exact (htop _ _).symm

end LeafRuns

/-! ## The pairs of the local composites -/

section Local

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n : ℕ} {S : CouponSignature n} {H : Type}
  [Group H] {readers : Fin n → ℕ} {d : ℕ} (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
  (ws : WordProgram) (wp : CExpr S → List ℕ) (P : ProbeTables M hsize Λ val) (X : CompressedExpansion S)
  (wt : Λ → ℕ) (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels RT.Perms readers e → Prop)
  (lift : Fin n → H) (ty : List (Fin n) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
  (twistOf : ℕ → RT.Perms)

/-- **The table of the local maps of a closure at a key**, at a twist: the local key at the lifts at a listed key,
the entry of least weight otherwise. -/
def coreLocTabG (k : Option (ℕ × Word × Word)) (a : CoreValue readers d) (ρ : H) (h : RT.Perms) (s : H) :
    P.LEntry :=
  match k with
  | some k => localKeyL code hrL P X wt Cons lift ty lmatL k.1 k.2.1 k.2.2 a.1 ρ h s
  | none => localNone P wt

/-- **The table of the local map of a table coupon at a value is the table at its key** (Lemma 14.37), when the word
coordinates of the table entries are their reader slots and the listed entries of its label are listed keys. -/
theorem coreLTL_table_tab (KLE : List (ℕ × Word × Word))
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    {l : ℕ} {s t : ℕ × Bool}
    (hKLE : ∀ e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → (l, portWordAt ws s, portWordAt ws t) ∈ KLE)
    (off : ℕ) (ρ σ : H) (a : CoreValue readers d) :
    coreLTL code hrL ws wp P X wt Cons lift ty lmatL twistOf (.table l s t) off ρ σ a =
      coreLocTabG code hrL P X wt Cons lift ty lmatL (coreLocKeyOf KLE l (portWordAt ws s) (portWordAt ws t)) a ρ
        (twistOf a.2.1) σ := by
  rw [coreLTL, nVars_table, List.take_zero, List.drop_zero,
    localKeyTL_table code hrL ws wp P X wt Cons lift ty lmatL hwp]
  unfold coreLocKeyOf
  by_cases hm : (l, portWordAt ws s, portWordAt ws t) ∈ KLE
  · simp only [hm, ↓reduceIte, coreLocTabG]
  · simp only [hm, ↓reduceIte, coreLocTabG]
    have hX : X.table l (portWordAt ws s) (portWordAt ws t) = none := by
      rcases hx : X.table l (portWordAt ws s) (portWordAt ws t) with _ | e
      · rfl
      · exact absurd (hKLE e hx) hm
    exact localKeyL_none hX _ _ _ _

/-- A node of the kind of a local coupon followed by a node is a table coupon followed by a node. -/
theorem exists_local_of_coreKind {localL stripL leafL : ℕ → Bool} {c : CExpr S}
    (h : coreKind localL stripL leafL c = .local) : ∃ l s t g, c = .comp (.table l s t) g := by
  cases c with
  | comp f g =>
      cases f with
      | table l s t => exact ⟨l, s, t, g, rfl⟩
      | _ => simp only [coreKind] at h; split_ifs at h
  | table l s t => simp only [coreKind] at h; split_ifs at h
  | tensor f g => simp only [coreKind] at h; split at h <;> simp_all
  | _ => simp [coreKind] at h

end Local

section LocalTabs

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n : ℕ} {S : CouponSignature n} {H : Type}
  [Group H] [Fintype H] [DecidableEq H] {readers : Fin n → ℕ} {d : ℕ}
  (P : ProbeTables M hsize Λ val) (cw : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion S)
  (wt : Λ → ℕ) (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels RT.Perms readers e → Prop)
  (lift : Fin n → H) (ty : List (Fin n) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
  (twistOf : ℕ → RT.Perms) (KLE : List (ℕ × Word × Word)) {Kmax Omax : ℕ} {I : Type} {eI : BitEncoding I}
  {eK : BitEncoding (Option (ℕ × Word × Word))} (kP : Program I (Option (ℕ × Word × Word)) eI eK)
  (ξP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax)))
  (pfP pgP ρP σP : Program I H eI (liftBits H))

/-- The value of the pairs of a local composite at a key and the finite data. -/
def locPairsAt (k : Option (ℕ × Word × Word)) (z : CoreShape Kmax Omax × H × H × H × H) :
    List (ℕ × Fin (coreDirN P)) :=
  localPairs P (shapeValues readers d z.1) (valueCode readers d z.1)
    (fun a => coreLocTabG code hrL P X wt Cons lift ty lmatL k a z.2.2.2.1 (twistOf a.2.1) z.2.2.2.2)
    (fun _ => act (permTwist z.2.1 z.2.2.1 z.2.2.2.1) 1) fun a => coreTwistOf cw a.2.1

/-- **The pairs of a local composite at the codes, as a program** (Lemma 14.36): a fixed table at the key of
its first arm, the shape of the reading, the permutations of the output words of the two arms, the right lift and the
twist. -/
def locSupTabP : Program I (List (ℕ × Fin (coreDirN P))) eI
    (listBitEncoding (prodBitEncoding NB (finBitEncoding (coreDirN P)))) :=
  keyedTabProgram eK (prodBitEncoding (finTypeBits (CoreShape Kmax Omax)) (prodBitEncoding (liftBits H)
      (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H) (liftBits H))))) _ (none :: KLE.map some)
    (locPairsAt P cw act code hrL X wt Cons lift ty lmatL twistOf) [] kP
    (ξP.fanout (pfP.fanout (pgP.fanout (ρP.fanout σP))))

/-- **The pairs with a label of a local composite at the codes, as a program** (Lemma 14.36). -/
def locDirTabP (kP' : Program I (Fin (coreDirN P)) eI (finBitEncoding (coreDirN P))) :
    Program I (List (ℕ × Fin (coreDirN P))) eI
      (listBitEncoding (prodBitEncoding NB (finBitEncoding (coreDirN P)))) :=
  keyedTabProgram eK (prodBitEncoding (finTypeBits (CoreShape Kmax Omax)) (prodBitEncoding (liftBits H)
      (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H)
        (finBitEncoding (coreDirN P))))))) _ (none :: KLE.map some)
    (fun k z => localDirPairs P (shapeValues readers d z.1) (valueCode readers d z.1)
      (fun a => coreLocTabG code hrL P X wt Cons lift ty lmatL k a z.2.2.2.1 (twistOf a.2.1) z.2.2.2.2.1)
      (fun _ => act (permTwist z.2.1 z.2.2.1 z.2.2.2.1) 1) (fun a => coreTwistOf cw a.2.1) z.2.2.2.2.2)
    [] kP (ξP.fanout (pfP.fanout (pgP.fanout (ρP.fanout (σP.fanout kP')))))

end LocalTabs

section LocalRuns

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n : ℕ} {S : CouponSignature n} {H : Type}
  [Group H] [Fintype H] [DecidableEq H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : RT.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {N q : ℕ} (Wk : CoreWalk RT S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion S)
  (wt : Λ → ℕ) (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels RT.Perms readers e → Prop)
  (lift : Fin n → H) (ty : List (Fin n) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
  (twistOf : ℕ → RT.Perms) (KLE : List (ℕ × Word × Word)) {Kmax Omax : ℕ} {I : Type} {eI : BitEncoding I}
  {eK : BitEncoding (Option (ℕ × Word × Word))} (kP : Program I (Option (ℕ × Word × Word)) eI eK)
  (ξP : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax)))
  (pfP pgP ρP σP : Program I H eI (liftBits H))

variable (ws : WordProgram) (wp : CExpr S → List ℕ)
  (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
  {l : ℕ} {s t : ℕ × Bool} {g : CExpr S}
  (hKLE : ∀ e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → (l, portWordAt ws s, portWordAt ws t) ∈ KLE)
  (off : ℕ) (i : I) (hk : kP.run i = coreLocKeyOf KLE l (portWordAt ws s) (portWordAt ws t))
  (hpf : pfP.run i = Wk.outP (.table l s t)) (hpg : pgP.run i = Wk.outP g)
include hwp hKLE hk hpf hpg

/-- **The table of the pairs of a local composite reads its pairs at the codes** (Lemmas 14.36 and 14.37):
at the key of its first arm and the permutations of the output words of its arms. -/
theorem locSupTabP_run :
    (locSupTabP Ev.P Wk.code Wk.act code hrL X wt Cons lift ty lmatL twistOf KLE kP ξP pfP pgP ρP σP).run i =
      localPairs Ev.P (shapeValues readers d (ξP.run i)) (valueCode readers d (ξP.run i))
        (coreLTL code hrL ws wp Ev.P X wt Cons lift ty lmatL twistOf (coreFirstArm (.comp (.table l s t) g)) off
          (ρP.run i) (σP.run i))
        (coreLocTop readers d Wk (.comp (.table l s t) g) (ρP.run i)) fun a => coreTwistOf Wk.code a.2.1 := by
  rw [locSupTabP, keyedTabProgram_run _ _ _ _ _ _ _ _ i (hk ▸ coreLocKeyOf_mem KLE _ _ _), hk]
  simp only [Program.fanout_run, locPairsAt, hpf, hpg]
  congr 1
  funext a
  exact (coreLTL_table_tab code hrL ws wp Ev.P X wt Cons lift ty lmatL twistOf KLE hwp hKLE off _ _ a).symm

/-- **The table of the pairs with a label of a local composite reads its pairs at the codes.** -/
theorem locDirTabProgram_run (kP' : Program I (Fin (coreDirN Ev.P)) eI (finBitEncoding (coreDirN Ev.P))) :
    (locDirTabP Ev.P Wk.code Wk.act code hrL X wt Cons lift ty lmatL twistOf KLE kP ξP pfP pgP ρP σP kP').run i =
      localDirPairs Ev.P (shapeValues readers d (ξP.run i)) (valueCode readers d (ξP.run i))
        (coreLTL code hrL ws wp Ev.P X wt Cons lift ty lmatL twistOf (coreFirstArm (.comp (.table l s t) g)) off
          (ρP.run i) (σP.run i))
        (coreLocTop readers d Wk (.comp (.table l s t) g) (ρP.run i)) (fun a => coreTwistOf Wk.code a.2.1)
        (kP'.run i) := by
  rw [locDirTabP, keyedTabProgram_run _ _ _ _ _ _ _ _ i (hk ▸ coreLocKeyOf_mem KLE _ _ _), hk]
  simp only [Program.fanout_run, hpf, hpg]
  congr 1
  funext a
  exact (coreLTL_table_tab code hrL ws wp Ev.P X wt Cons lift ty lmatL twistOf KLE hwp hKLE off _ _ a).symm

end LocalRuns

end SymPlGH.Evaluation.Odd.Record
