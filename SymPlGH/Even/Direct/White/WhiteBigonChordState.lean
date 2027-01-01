module

public import SymPlGH.Even.Direct.White.WhiteBigonChordConfig
public import SymPlGH.Even.Direct.PlaneNesting
public import SymPlGH.Even.Direct.Bigon.BigonPrepare

/-!
# The move of tag 3 on a white bigon read as one chord, on the replay state

Theorem 14.10 and Lemma 14.23. The move first exchanges the leg name of
the corner of every dart of the segment with a new name (`chordRename`), so that the new strip on the stem reads the
new name and writes the leg name, which the unfolded corner reads again; it appends the empty word read by the
grouping junctions; and it replaces the old region of the chord with the corners of the rest of the segment by the
unfolded new region (`tag3WriteChord`). Its value is `q⁻¹` times the value of the drawing
(`tag3WriteChord_value`). On the replay state the move records a continuation of the outer ribbon `e₃` of the deleted
`Q` stem onto every new `Y` ribbon and lists a strand start at every position of the new `Y` ribbons
(`tag3StateChord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The darts of the black face of the deleted `Q` after the surviving `P`, up to the deleted `Q`. -/
def LiveMap.chordRun (M : LiveMap) (d : ℕ) : List ℕ :=
  M.faceRun (M.face (M.face (M.bigonQ d))) (M.bigonQ d) M.count

/-- The darts of the segment of the merged face (Theorem 14.10): the surviving `P`, then the run. -/
def LiveMap.chordDarts (M : LiveMap) (d : ℕ) : List ℕ := M.face (M.bigonQ d) :: M.chordRun d

/-- The corners of the segment with the names of the move. -/
def chordSeg (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base d : ℕ) : List SegTerm :=
  chordTerms M fringe base 0 (M.chordDarts d)

/-- The corners of the segment after the surviving `P`. -/
def chordRest (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base d : ℕ) : List SegTerm :=
  fringeTerms base 1 (fringe (M.face (M.bigonQ d))) ++
    chordTerms M fringe base (1 + (fringe (M.face (M.bigonQ d))).length) (M.chordRun d)

/-- The chord segment is the live term of the bigon face followed by the rest. -/
theorem chordSeg_eq (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base d : ℕ) :
    chordSeg M fringe base d = liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d := by
  simp [chordSeg,LiveMap.chordDarts,chordTerms,chordRest]

/-- The renaming of the move: the leg name of the corner of every dart of the segment and its new name are
exchanged. -/
def chordRename (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base d : ℕ) : ℕ → ℕ :=
  pairSwap (chordLegPairs M fringe base 0 (M.chordDarts d))

/-- **The names of the chord in a written state** (Theorem 14.10): the roots and legs of the two
deleted corners, the leg of
the surviving `P` after the renaming and the leg of the surviving `Q`, the host ribbons around the two black faces,
the `Y` ribbons of the two strips, and the two names `a'`, `c'` of the proof. -/
def chordNamesOf (M : LiveMap) (hostIn root : ℕ → ℕ) (d e₁ u w e₃ base : ℕ) : ChordNames :=
  { rx := root (M.bigonP d), ry := root (M.bigonQ d), lx₁ := legName (M.name (M.bigonP d)),
    ly₂ := legName (M.name (M.bigonQ d)), lx₂ := chordFresh base 0 4,
    ly₁ := legName (M.name (M.face (M.bigonP d))), a := hostIn (M.bigonP d),
    h₁ := hostName (M.name (M.bigonP d)), b := hostName (M.name (M.face (M.bigonP d))), c := hostIn (M.bigonQ d),
    h₂ := hostName (M.name (M.bigonQ d)), d := hostName (M.name (M.face (M.bigonQ d))), e₁ := e₁, u := u, w := w,
    e₃ := e₃, a' := base, c' := base + 3 }

/-- The drawing before the replacement: renamed by the move and with the empty word appended. -/
def chordPrepared (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base d : ℕ) (m : Macro) : Macro :=
  (m.rename (chordRename M fringe base d)).extendWords [.empty]

/-- The new `Y` ribbons of a segment: the outer ribbon of every strip and the ribbon written by every junction but the
last. -/
abbrev segYs (ts : List SegTerm) : List ℕ := ts.map SegTerm.yo ++ ts.dropLast.map SegTerm.y

/-- The new `Y` ribbons of the move: those of its segment. -/
def chordNewYs (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base d : ℕ) : List ℕ :=
  segYs (chordSeg M fringe base d)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The move of tag 3 on a white bigon read as one chord, on the drawing** (Section 14). -/
def tag3WriteChord (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ) (fringe : ℕ → List FringeLeaf)
    (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (base : ℕ) (m : Macro) : Macro :=
  T.tag3WriteChordSeg ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
    ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)) IO Oold
    (chordNamesOf M hostIn root d e₁ u w e₃ base) m.1.length (m.address e₃)
    (liveTerm M base 0 (M.face (M.bigonQ d))) (chordRest M fringe base d) (chordPrepared M fringe base d m)

/-- **The move of tag 3 on a white bigon read as one chord, on the replay state** (Section 14): the new
drawing; the wiring record with a continuation of the whole word of `e₃` onto every new `Y` ribbon; the strand starts
of the state (Lemma 14.34); the same probes; the nesting record of the new drawing. -/
def tag3StateChord (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ) (fringe : ℕ → List FringeLeaf)
    (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (s : MacroState) : MacroState :=
  let m' := T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s.freshBase s.1
  let ys := chordNewYs M fringe s.freshBase d
  let len := (macroWord s.1 e₃).length
  (m',(s.wiring ++ contEvents e₃ len ys,(s.strands,(s.probes,m'.nestingOf))))

/-- **The move on a white bigon read as one chord keeps the strand starts** (for Lemma 14.13). -/
theorem tag3StateChord_strands (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (s : MacroState) :
    (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).strands = s.strands := by
  simp only [tag3StateChord]

/-- **The move of tag 3 on a white bigon read as one chord takes the value to `q⁻¹` times the new value**
(Section 14): the renaming is a bijection of the names, the appended word is read by no node, and the
replacement is the identity of `tag3WriteChordSeg_value` on the prepared drawing. -/
theorem tag3WriteChord_value (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (base : ℕ) (m : Macro)
    (U W : Word) (wf : m.WellFormed) (inj : Function.Injective (chordRename M fringe base d))
    (he₃ : e₃ ∈ m.2.1.map Prod.fst) (hW : macroWord m e₃ = W)
    (rest : (chordPrepared M fringe base d m).WellFormed →
      let n := chordNamesOf M hostIn root d e₁ u w e₃ base
      let σ := chordRename M fringe base d
      let m₀ := chordPrepared M fringe base d m
      let legsX := (legs (M.vertex (M.bigonP d))).map σ
      let legsY := (legs (M.vertex (M.bigonQ d))).map σ
      let t₁ := liveTerm M base 0 (M.face (M.bigonQ d))
      let ts := chordRest M fringe base d
      t₁.shore = false ∧ segFinish n.a' (t₁ :: ts) = n.c ∧
      (segCorners T.L n.d ts ++ T.chordOld legsX legsY Oold n).Subperm m₀.2.2 ∧
      (portList Oold).Perm (IO ++ (IO ++ [n.u,n.w])) ∧
      (∀ t ∈ t₁ :: ts, t.ℓ ∉ m₀.ribbonNames ∧ t.x ∉ m₀.ribbonNames ∧ t.yo ∉ m₀.ribbonNames ∧
        t.y ∉ m₀.ribbonNames) ∧
      n.a' ∉ m₀.ribbonNames ∧ n.c' ∉ m₀.ribbonNames ∧
      legsX.Nodup ∧ n.rx ∈ legsX ∧ n.lx₂ ∈ legsX ∧ legsY.Nodup ∧ n.ry ∈ legsY ∧ n.ly₁ ∈ legsY ∧
      (n.c' :: n.e₃ :: n.a :: n.w :: n.a' :: (t₁ :: ts).flatMap SegTerm.names).Nodup ∧
      macroWord m₀ n.rx = [(T.L.strand false,false)] ∧ macroWord m₀ n.lx₁ = [(T.L.strand false,false)] ∧
      macroWord m₀ n.ry = [(T.L.strand true,false)] ∧ macroWord m₀ n.ly₂ = [(T.L.strand true,false)] ∧
      macroWord m₀ n.u = U ∧ macroWord m₀ n.e₁ = U ∧ macroWord m₀ n.w = W ∧ macroWord m₀ n.e₃ = W ∧
      macroWord m₀ n.h₁ = [(T.L.host,false)] ∧ macroWord m₀ n.h₂ = [(T.L.host,false)] ∧
      macroWord m₀ n.a = [(T.L.host,false)] ∧ macroWord m₀ n.b = [(T.L.host,false)] ∧
      macroWord m₀ n.ly₁ = [(T.L.strand true,false)] ∧
      (∀ t ∈ t₁ :: ts, macroWord m₀ t.r = [(T.L.strand t.shore,false)] ∧
        macroWord m₀ t.out = [(T.L.host,false)]) ∧
      (∀ a ∈ U, a.1 ∈ T.oldLetters) ∧ (∀ a ∈ W, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 W ∧
      ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass false) W U (fun n' w' =>
        regionValue T.alphabet m₀.1 (macroWord m₀) IO Oold (Function.update (Function.update c n.u n') n.w w'))) :
    macroDenote T.alphabet m =
      (T.q : K)⁻¹ * macroDenote T.alphabet (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) := by
  set m₀ := chordPrepared M fringe base d m with hm₀
  have wfR : (m.rename (chordRename M fringe base d)).WellFormed := Macro.wellFormed_rename m wf _ inj
  have wf₀ : m₀.WellFormed := (m.rename (chordRename M fringe base d)).wellFormed_extendWords wfR _
  have empty : m₀.1.word m.1.length = [] := by
    show (m.1 ++ [WordNode.empty]).word m.1.length = []
    exact WordProgram.word_snoc_empty m.1
  have hW' : m₀.1.word (m.address e₃) = W := by
    show (m.1 ++ [WordNode.empty]).word (m.address e₃) = W
    rw [WordProgram.word_append m.1 _ (Macro.address_lt m wf e₃ he₃),← hW]
    rfl
  obtain ⟨s₁,last,sub,Oports,freshSeg,freshA',freshC',ndX,rxX,lxX,ndY,ryY,lyY,segNd,wrx,wlx₁,wry,wly₂,wu,we₁,ww,
    we₃,wh₁,wh₂,wa,wb,wly₁,wts,oldU,oldW,based,natural⟩ := rest wf₀
  have v := T.tag3WriteChordSeg_value m₀ wf₀ _ _ IO Oold (chordNamesOf M hostIn root d e₁ u w e₃ base) U W
    m.1.length (m.address e₃) empty hW' (liveTerm M base 0 (M.face (M.bigonQ d))) (chordRest M fringe base d) s₁ rfl
    rfl last sub Oports freshSeg freshA' freshC' ndX rxX lxX ndY ryY lyY segNd wrx wlx₁ wry wly₂ wu we₁ ww we₃ wh₁
    wh₂ wa wb wly₁ wts oldU oldW based natural
  calc macroDenote T.alphabet m = macroDenote T.alphabet m₀ := by
        rw [hm₀,chordPrepared,macroDenote_extendWords T.alphabet _ wfR,macroDenote_rename T.alphabet inj]
    _ = _ := v

end ReplayTable

end SymPlGH.Record.Direct
