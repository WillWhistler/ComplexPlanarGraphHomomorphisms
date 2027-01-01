module

public import SymPlGH.Even.Direct.IdWordDecoProps
public import SymPlGH.Algorithm.Bands.FnValues

/-!
# The reconstruction on addresses written on the decorated program

See Lemma 14.34. A count is read by its binary
digits, with the same doubling identity for blocks of unequal sizes, and a power or a whole block has one address. The
reconstruction of the values on addresses (`valRecF`) written on the decorated program (`valRecFD`), an application node
written as a decoration: an isolation by a repetition of the applied unit (`isoD`), a move by a slice, reversed when
flagged (`moveD`), and a batch as the blocks of powers by doubling (`geoWordD`) on the word it repeats (`batchBaseD`).
On the image of a word program it is the reconstruction itself (`valRecFD_toDeco`, `foldl_valRecFD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

open SymPlGH.Record.Direct

variable {B : Type}

/-- The state of the reconstruction on addresses on the decorated program: the program, the current word and the
function program. -/
abbrev ValStD (B : Type) := DecoProgram × ℕ × List (FnNode B)

/-- **An isolation on the decorated program**: the unit under the code, repeated, after the current word. -/
def isoD (ps : DecoProgram) (root w f : ℕ) : DecoProgram × ℕ :=
  DecoProgram.push (repD (DecoProgram.push (DecoProgram.push ps (idLetter 0)).1
      (.deco f (DecoProgram.push ps (idLetter 0)).2)).1
    (DecoProgram.push (DecoProgram.push ps (idLetter 0)).1 (.deco f (DecoProgram.push ps (idLetter 0)).2)).2 w).1
    (.cat root (repD (DecoProgram.push (DecoProgram.push ps (idLetter 0)).1
      (.deco f (DecoProgram.push ps (idLetter 0)).2)).1
      (DecoProgram.push (DecoProgram.push ps (idLetter 0)).1 (.deco f (DecoProgram.push ps (idLetter 0)).2)).2 w).2)

/-- The slice of a word on the decorated program, reversed by a dual when flagged. -/
def sliceRevD (ps : DecoProgram) (root s l : ℕ) (ρ : Bool) : DecoProgram × ℕ :=
  if ρ then DecoProgram.push (idSliceD ps root s l).1 (.dual (idSliceD ps root s l).2) else idSliceD ps root s l

/-- **A move on the decorated program**: the slice, reversed when flagged, under the code, after the current word. -/
def moveD (ps : DecoProgram) (root l s : ℕ) (ρ : Bool) (f : ℕ) : DecoProgram × ℕ :=
  DecoProgram.push (DecoProgram.push (sliceRevD ps root s l ρ).1 (.deco f (sliceRevD ps root s l ρ).2)).1
    (.cat root (DecoProgram.push (sliceRevD ps root s l ρ).1 (.deco f (sliceRevD ps root s l ρ).2)).2)

/-- **One slice of a batch on the decorated program**, joined after the word at `q.2`. -/
def sliceWordFD (root : ℕ) (q : DecoProgram × ℕ) (x : ℕ × ℕ × Bool × ℕ) : DecoProgram × ℕ :=
  DecoProgram.push (DecoProgram.push (sliceRevD q.1 root x.1 x.2.1 x.2.2.1).1
      (.deco x.2.2.2 (sliceRevD q.1 root x.1 x.2.1 x.2.2.1).2)).1
    (.cat q.2 (DecoProgram.push (sliceRevD q.1 root x.1 x.2.1 x.2.2.1).1
      (.deco x.2.2.2 (sliceRevD q.1 root x.1 x.2.1 x.2.2.1).2)).2)

/-- **The word repeated by a batch on the decorated program.** -/
def batchBaseD (ps : DecoProgram) (root t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) (img : Bool) : DecoProgram × ℕ :=
  if img then
    DecoProgram.push (idSliceD ps root (DecoProgram.len ps root - (sl.map fun x => x.2.1).sum)
        (sl.map fun x => x.2.1).sum).1
      (.deco t (idSliceD ps root (DecoProgram.len ps root - (sl.map fun x => x.2.1).sum)
        (sl.map fun x => x.2.1).sum).2)
  else sl.foldl (sliceWordFD root) (DecoProgram.push ps .empty)

/-- The word of `w` under the power at `p` on the decorated program, absent for one. -/
def appOD (ps : DecoProgram) (p : Option ℕ) (w : ℕ) : DecoProgram × ℕ :=
  match p with
  | none => (ps, w)
  | some p => DecoProgram.push ps (.deco p w)

/-- **One bit of the blocks of powers by doubling on the decorated program.** -/
def geoBitD (t y : ℕ) (desc : Bool) (q : (DecoProgram × ℕ) × (List (FnNode B) × Option ℕ)) (bit : Bool) :
    (DecoProgram × ℕ) × (List (FnNode B) × Option ℕ) :=
  (if bit then DecoProgram.push (DecoProgram.push (DecoProgram.push (appOD q.1.1 q.2.2 q.1.2).1
        (if desc then .cat (appOD q.1.1 q.2.2 q.1.2).2 q.1.2 else .cat q.1.2 (appOD q.1.1 q.2.2 q.1.2).2)).1
      (.deco t (DecoProgram.push (appOD q.1.1 q.2.2 q.1.2).1
        (if desc then .cat (appOD q.1.1 q.2.2 q.1.2).2 q.1.2 else .cat q.1.2 (appOD q.1.1 q.2.2 q.1.2).2)).2)).1
      (if desc then .cat (DecoProgram.push (DecoProgram.push (appOD q.1.1 q.2.2 q.1.2).1
        (if desc then .cat (appOD q.1.1 q.2.2 q.1.2).2 q.1.2 else .cat q.1.2 (appOD q.1.1 q.2.2 q.1.2).2)).1
        (.deco t (DecoProgram.push (appOD q.1.1 q.2.2 q.1.2).1
          (if desc then .cat (appOD q.1.1 q.2.2 q.1.2).2 q.1.2 else .cat q.1.2 (appOD q.1.1 q.2.2 q.1.2).2)).2)).2 y
      else .cat y (DecoProgram.push (DecoProgram.push (appOD q.1.1 q.2.2 q.1.2).1
        (if desc then .cat (appOD q.1.1 q.2.2 q.1.2).2 q.1.2 else .cat q.1.2 (appOD q.1.1 q.2.2 q.1.2).2)).1
        (.deco t (DecoProgram.push (appOD q.1.1 q.2.2 q.1.2).1
          (if desc then .cat (appOD q.1.1 q.2.2 q.1.2).2 q.1.2 else .cat q.1.2 (appOD q.1.1 q.2.2 q.1.2).2)).2)).2)
    else DecoProgram.push (appOD q.1.1 q.2.2 q.1.2).1
      (if desc then .cat (appOD q.1.1 q.2.2 q.1.2).2 q.1.2 else .cat q.1.2 (appOD q.1.1 q.2.2 q.1.2).2),
    fpPowBit t q.2 bit)

/-- **The blocks `t^j y` for `j < k` on the decorated program**, by doubling from the leading bit of `k`. -/
def geoWordD (ps : DecoProgram) (fp : List (FnNode B)) (t y k : ℕ) (desc : Bool) :
    (DecoProgram × ℕ) × (List (FnNode B) × Option ℕ) :=
  k.bits.reverse.foldl (geoBitD t y desc) (DecoProgram.push ps .empty, (fp, none))

/-- **One record of the reconstruction on addresses on the decorated program.** -/
def valRecFD (st : ValStD B) : CRecord ℕ → ValStD B
  | .iso w _ f => ((isoD st.1 st.2.1 w f).1, (isoD st.1 st.2.1 w f).2, st.2.2)
  | .move l s ρ f => ((moveD st.1 st.2.1 l s ρ f).1, (moveD st.1 st.2.1 l s ρ f).2, st.2.2)
  | .batch k t sl img =>
      ((DecoProgram.push (geoWordD (batchBaseD st.1 st.2.1 t sl img).1 st.2.2 t (batchBaseD st.1 st.2.1 t sl img).2 k
          (!img)).1.1 (.cat st.2.1 (geoWordD (batchBaseD st.1 st.2.1 t sl img).1 st.2.2 t
            (batchBaseD st.1 st.2.1 t sl img).2 k (!img)).1.2)).1,
        (DecoProgram.push (geoWordD (batchBaseD st.1 st.2.1 t sl img).1 st.2.2 t (batchBaseD st.1 st.2.1 t sl img).2 k
          (!img)).1.1 (.cat st.2.1 (geoWordD (batchBaseD st.1 st.2.1 t sl img).1 st.2.2 t
            (batchBaseD st.1 st.2.1 t sl img).2 k (!img)).1.2)).2,
        (geoWordD (batchBaseD st.1 st.2.1 t sl img).1 st.2.2 t (batchBaseD st.1 st.2.1 t sl img).2 k (!img)).2.1)

/-! ## On the image of a word program -/

/-- Pushing a node commutes with the translation of word programs to decorated programs. -/
alias push_toDeco' := SymPlGH.Algorithm.Bands.WProg.push_toDeco

/-- The decorated identity slice is the translation of the word identity slice. -/
theorem idSliceD_toDeco (wp : WProg) (i s l : ℕ) :
    idSliceD (WProg.toDeco wp) i s l = (WProg.toDeco (WProg.slice wp i s l).1, (WProg.slice wp i s l).2) :=
  WProg.slice_toDeco wp i s l

/-- The decorated reversed slice is the translation of the word reversed slice. -/
theorem sliceRevD_toDeco (wp : WProg) (root s l : ℕ) (ρ : Bool) :
    sliceRevD (WProg.toDeco wp) root s l ρ =
      (WProg.toDeco (sliceRevF wp root s l ρ).1, (sliceRevF wp root s l ρ).2) := by
  unfold sliceRevD sliceRevF
  rw [idSliceD_toDeco]
  cases ρ
  · rfl
  · exact push_toDeco' _ (.rev _)

/-- The decorated isometry step is the translation of the word isometry step. -/
theorem isoD_toDeco (wp : WProg) (root w : ℕ) (ρ : Bool) (f : ℕ) :
    isoD (WProg.toDeco wp) root w f = (WProg.toDeco (valRec (wp, root) (.iso w ρ f)).1,
      (valRec (wp, root) (.iso w ρ f)).2) := by
  unfold isoD valRec
  rw [show idLetter 0 = (WNode.unit 0).toDeco from rfl, push_toDeco']
  rw [show DecoNode.deco f (WProg.push wp (.unit 0)).2 = (WNode.app f (WProg.push wp (.unit 0)).2).toDeco from rfl,
    push_toDeco', repD_toDeco]
  exact push_toDeco' _ (.cat _ _)

/-- The decorated move step is the translation of the word move step. -/
theorem moveD_toDeco (wp : WProg) (root l s : ℕ) (ρ : Bool) (f : ℕ) :
    moveD (WProg.toDeco wp) root l s ρ f = (WProg.toDeco (valRec (wp, root) (.move l s ρ f)).1,
      (valRec (wp, root) (.move l s ρ f)).2) := by
  unfold moveD
  rw [sliceRevD_toDeco]
  rw [show DecoNode.deco f (sliceRevF wp root s l ρ).2 = (WNode.app f (sliceRevF wp root s l ρ).2).toDeco from rfl,
    push_toDeco']
  rw [show DecoNode.cat root (WProg.push (sliceRevF wp root s l ρ).1 (.app f (sliceRevF wp root s l ρ).2)).2 =
      (WNode.cat root (WProg.push (sliceRevF wp root s l ρ).1 (.app f (sliceRevF wp root s l ρ).2)).2).toDeco
      from rfl, push_toDeco']
  rfl

/-- One decorated slice-word step is the translation of the word step. -/
theorem sliceWordFD_toDeco (root : ℕ) (q : WProg × ℕ) (x : ℕ × ℕ × Bool × ℕ) :
    sliceWordFD root (WProg.toDeco q.1, q.2) x = (WProg.toDeco (sliceWordF root q x).1, (sliceWordF root q x).2) := by
  unfold sliceWordFD
  rw [sliceWordF_eq]
  simp only
  rw [sliceRevD_toDeco]
  rw [show DecoNode.deco x.2.2.2 (sliceRevF q.1 root x.1 x.2.1 x.2.2.1).2 =
      (WNode.app x.2.2.2 (sliceRevF q.1 root x.1 x.2.1 x.2.2.1).2).toDeco from rfl, push_toDeco']
  exact push_toDeco' _ (.cat _ _)

/-- The decorated slice-word fold is the translation of the word fold. -/
theorem foldl_sliceWordFD_toDeco (root : ℕ) : ∀ (sl : List (ℕ × ℕ × Bool × ℕ)) (q : WProg × ℕ),
    sl.foldl (sliceWordFD root) (WProg.toDeco q.1, q.2) =
      (WProg.toDeco (sl.foldl (sliceWordF root) q).1, (sl.foldl (sliceWordF root) q).2)
  | [], _ => rfl
  | x :: sl, q => by
      rw [List.foldl_cons, List.foldl_cons, sliceWordFD_toDeco]
      exact foldl_sliceWordFD_toDeco root sl _

/-- The decorated batch base is the translation of the word batch base. -/
theorem batchBaseD_toDeco (wp : WProg) (root t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) (img : Bool) :
    batchBaseD (WProg.toDeco wp) root t sl img =
      (WProg.toDeco (batchBase wp root t sl img).1, (batchBase wp root t sl img).2) := by
  unfold batchBaseD batchBase
  cases img
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show DecoProgram.push (WProg.toDeco wp) .empty = (WProg.toDeco (WProg.push wp .nil).1,
        (WProg.push wp .nil).2) from push_toDeco' wp .nil]
    exact foldl_sliceWordFD_toDeco root sl _
  · simp only [↓reduceIte]
    rw [WProg.len_toDeco, idSliceD_toDeco]
    exact push_toDeco' _ (.app _ _)

/-- Applying an optional prefix in the decorated word program agrees with decorating the result of
    the undecorated application. -/
theorem appOD_toDeco (wp : WProg) (p : Option ℕ) (w : ℕ) :
    appOD (WProg.toDeco wp) p w = (WProg.toDeco (appO wp p w).1, (appO wp p w).2) := by
  cases p with
  | none => rfl
  | some p => exact push_toDeco' wp (.app p w)

/-- One decorated bit step of the geometric construction is the translation of the word step. -/
theorem geoBitD_toDeco (t y : ℕ) (desc : Bool) (q : (WProg × ℕ) × (List (FnNode B) × Option ℕ)) (bit : Bool) :
    geoBitD t y desc ((WProg.toDeco q.1.1, q.1.2), q.2) bit =
      ((WProg.toDeco (geoBit t y desc q bit).1.1, (geoBit t y desc q bit).1.2), (geoBit t y desc q bit).2) := by
  unfold geoBitD geoBit
  simp only
  rw [appOD_toDeco]
  have hd : DecoProgram.push (WProg.toDeco (appO q.1.1 q.2.2 q.1.2).1)
      (if desc then DecoNode.cat (appO q.1.1 q.2.2 q.1.2).2 q.1.2 else DecoNode.cat q.1.2 (appO q.1.1 q.2.2 q.1.2).2) =
      (WProg.toDeco (WProg.push (appO q.1.1 q.2.2 q.1.2).1 (if desc then .cat (appO q.1.1 q.2.2 q.1.2).2 q.1.2
        else .cat q.1.2 (appO q.1.1 q.2.2 q.1.2).2)).1, (WProg.push (appO q.1.1 q.2.2 q.1.2).1
          (if desc then .cat (appO q.1.1 q.2.2 q.1.2).2 q.1.2 else .cat q.1.2 (appO q.1.1 q.2.2 q.1.2).2)).2) := by
    cases desc <;> exact push_toDeco' _ (.cat _ _)
  rw [hd]
  cases bit
  · rfl
  · simp only [↓reduceIte]
    rw [show DecoNode.deco t (WProg.push (appO q.1.1 q.2.2 q.1.2).1 (if desc then .cat (appO q.1.1 q.2.2 q.1.2).2 q.1.2
        else .cat q.1.2 (appO q.1.1 q.2.2 q.1.2).2)).2 = (WNode.app t (WProg.push (appO q.1.1 q.2.2 q.1.2).1
          (if desc then .cat (appO q.1.1 q.2.2 q.1.2).2 q.1.2 else .cat q.1.2 (appO q.1.1 q.2.2 q.1.2).2)).2).toDeco
        from rfl, push_toDeco']
    cases desc <;> exact congrArg (fun z => (z, _)) (push_toDeco' _ (.cat _ _))

/-- The decorated bit steps of the geometric construction are the translation of the word steps. -/
theorem foldl_geoBitD_toDeco (t y : ℕ) (desc : Bool) : ∀ (bs : List Bool)
    (q : (WProg × ℕ) × (List (FnNode B) × Option ℕ)),
    bs.foldl (geoBitD t y desc) ((WProg.toDeco q.1.1, q.1.2), q.2) =
      ((WProg.toDeco (bs.foldl (geoBit t y desc) q).1.1, (bs.foldl (geoBit t y desc) q).1.2),
        (bs.foldl (geoBit t y desc) q).2)
  | [], _ => rfl
  | b :: bs, q => by
      rw [List.foldl_cons, List.foldl_cons, geoBitD_toDeco]
      exact foldl_geoBitD_toDeco t y desc bs _

/-- The decorated geometric word is the translation of the word geometric word. -/
theorem geoWordD_toDeco (wp : WProg) (fp : List (FnNode B)) (t y k : ℕ) (desc : Bool) :
    geoWordD (WProg.toDeco wp) fp t y k desc =
      ((WProg.toDeco (geoWord wp fp t y k desc).1.1, (geoWord wp fp t y k desc).1.2),
        (geoWord wp fp t y k desc).2) := by
  unfold geoWordD geoWord
  rw [show DecoProgram.push (WProg.toDeco wp) .empty = (WProg.toDeco (WProg.push wp .nil).1,
      (WProg.push wp .nil).2) from push_toDeco' wp .nil]
  exact foldl_geoBitD_toDeco t y desc _ ((WProg.push wp .nil), (fp, none))

/-- **On the image of a word program a record on the decorated program is the record of the reconstruction.** -/
theorem valRecFD_toDeco (st : WProg × ℕ × List (FnNode B)) (r : CRecord ℕ) :
    valRecFD (WProg.toDeco st.1, st.2.1, st.2.2) r =
      (WProg.toDeco (valRecF st r).1, (valRecF st r).2.1, (valRecF st r).2.2) := by
  cases r with
  | iso w ρ f =>
      simp only [valRecFD, valRecF]
      rw [isoD_toDeco _ _ _ ρ]
  | move l s ρ f =>
      simp only [valRecFD, valRecF]
      rw [moveD_toDeco]
  | batch k t sl img =>
      simp only [valRecFD, valRecF, batchGeo]
      rw [batchBaseD_toDeco, geoWordD_toDeco]
      rw [show DecoNode.cat st.2.1 (geoWord (batchBase st.1 st.2.1 t sl img).1 st.2.2 t
          (batchBase st.1 st.2.1 t sl img).2 k (!img)).1.2 =
          (WNode.cat st.2.1 (geoWord (batchBase st.1 st.2.1 t sl img).1
            st.2.2 t (batchBase st.1 st.2.1 t sl img).2 k (!img)).1.2).toDeco from rfl, push_toDeco']

/-- Folding the decorated value reconstruction over a list of coded records agrees with decorating
    the result of folding the undecorated reconstruction. -/
theorem foldl_valRecFD (rs : List (CRecord ℕ)) : ∀ st : WProg × ℕ × List (FnNode B),
    rs.foldl valRecFD (WProg.toDeco st.1, st.2.1, st.2.2) =
      (WProg.toDeco (rs.foldl valRecF st).1, (rs.foldl valRecF st).2.1, (rs.foldl valRecF st).2.2) := by
  induction rs with
  | nil => intro st; rfl
  | cons r rs ih =>
      intro st
      rw [List.foldl_cons, List.foldl_cons, valRecFD_toDeco]
      exact ih _

end SymPlGH.Algorithm.Bands
