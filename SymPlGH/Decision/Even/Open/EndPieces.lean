module

public import SymPlGH.Decision.Even.Open.KitCert
public import SymPlGH.Decision.Even.Open.Retire

/-!
# The pieces of the end trees

Section 14 and Theorem 42.1, read at a certificate (a tree is a finite plane tree of COPY vertices, strips
and decoders on one strand joined along the physical legs, with bends allowed): the layout pieces carry the piece
roles
(`PcLaws`), so the strand of each shore has a binary and a nullary COPY piece, a strip piece for every oriented table
letter and a piece for every decoder of the shore, on the leg of its kind (`kindOf`), with their parent legs and slots
(`copy2_shape`, `copy0_shape`, `strip_shape`, `decoder_shape`). A node of the interval calculation is read through its
slots (`exists_node`, `exists_mnode`): its state is the contraction of the flat tensor of its piece with the slot
matrix of its fill, the slots numbered row by row.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

/-- The words of the old letters of the certificate alphabet: the one-letter words of the remainders. -/
abbrev wordRem (s : Shape) (lay : EvenLayout) (o : (evenAug s lay).Rem) :
    Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem) :=
  wordOf (some o)

section Pieces

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} (M : Model (evenAug s lay) A) (Dt : M.WData)
  (h : EvenFlat M.r M.R M.D) (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d)
  {R : Cert.EvenRoles} {Q : Cert.PRoles} (hok : Cert.LayOK s lay) (hpc : Cert.PcLaws s lay R Q A)

omit M Dt h hP hE hok in
include hpc in
/-- **A tag of the piece roles is the tag of a layout piece.** -/
theorem exists_piece {t : Cert.PTag} (ht : t ∈ Q.2.2) : ∃ π : Fin lay.pieces.length, Q.tag π.val = t := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  refine ⟨⟨i, hpc.tagged ▸ hi⟩, ?_⟩
  show Q.2.2.getD i default = Q.2.2[i]
  exact List.getD_eq_getElem _ _ hi

omit M Dt h hP hE hok in
/-- The in-range lookup of a piece is the piece. -/
theorem pieces_getD (π : Fin lay.pieces.length) : lay.pieces.getD π.val default = lay.pieces.get π := by
  simp

omit M Dt h hP hE hok in
include hpc in
/-- Every piece of the layout has the shape of its tag. -/
theorem piece_shape (π : Fin lay.pieces.length) :
    (lay.pieces.get π).1 = (Cert.pieceShape lay R Q (Q.tag π.val)).1 ∧
      (lay.pieces.get π).2.1 = (Cert.pieceShape lay R Q (Q.tag π.val)).2 := by
  have hsh := hpc.shape π.val π.isLt
  rw [pieces_getD] at hsh
  exact Prod.mk.inj hsh

include hok in
/-- The parent code of the mark kind decodes to the mark kind. -/
theorem parent_mk : Cert.decPar lay (lay.mk + 1) = some (Cert.mkOf M Dt h hP hE hok) := by
  simp [Cert.decPar, Cert.mkOf, hok.mkLt]
  rfl

include hok in
/-- The slot code of the mark kind decodes to the mark kind. -/
theorem decSlot_mk : Cert.decSlot (evenAug s lay) lay (2 * lay.mk) = some (.inl (Cert.mkOf M Dt h hP hE hok)) := by
  simp [Cert.decSlot, Cert.mkOf, hok.mkLt]

omit M Dt h hP hE hok in
/-- The slot code of a remainder decodes to that remainder. -/
theorem decSlot_rem {r : ℕ} (hr : r < s.nrem) :
    Cert.decSlot (evenAug s lay) lay (2 * r + 1) = some (.inr ⟨r, hr⟩) := by
  have h1 : (2 * r + 1) % 2 = 1 := by omega
  have h2 : (2 * r + 1) / 2 = r := by omega
  simp [Cert.decSlot, h1, h2, hr]

/-- **The kind of the physical leg of the strand of a shore**: the mark kind for the shore `L`, the kind of `A_R` of the
piece roles for the shore `R`. -/
abbrev kindOf (hQ : Q.1 < lay.kinds.length) : Bool → (Cert.alphaOf M Dt h hP hE lay).Kind
  | false => Cert.mkOf M Dt h hP hE hok
  | true => ⟨Q.1, hQ⟩

/-- The parent code of the kind of a shore decodes to that kind. -/
theorem parent_kindOf (hQ : Q.1 < lay.kinds.length) (sh : Bool) :
    Cert.decPar lay (Q.kind lay sh + 1) = some (kindOf M Dt h hP hE hok hQ sh) := by
  cases sh
  · exact parent_mk M Dt h hP hE hok
  · simp [Cert.decPar, Cert.PRoles.kind, hQ]
    rfl

/-- The slot code of the kind of a shore decodes to that kind. -/
theorem decSlot_kindOf (hQ : Q.1 < lay.kinds.length) (sh : Bool) :
    Cert.decSlot (evenAug s lay) lay (2 * Q.kind lay sh) = some (.inl (kindOf M Dt h hP hE hok hQ sh)) := by
  cases sh
  · exact decSlot_mk M Dt h hP hE hok
  · simp [Cert.decSlot, Cert.PRoles.kind, hQ]

include hpc in
/-- **The binary COPY piece of the strand of a shore**: parent and both slots the leg of the strand. -/
theorem copy2_shape (sh : Bool) (π : Fin lay.pieces.length) (h0 : (Q.tag π.val).1 = 0)
    (hf : (Q.tag π.val).2.1 = sh) :
    (Cert.alphaOf M Dt h hP hE lay).parent π = some (kindOf M Dt h hP hE hok hpc.kindR.1 sh) ∧
      (Cert.alphaOf M Dt h hP hE lay).sig π =
        [.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh), .inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh)] := by
  obtain ⟨h1, h2⟩ := piece_shape hpc π
  simp only [Cert.pieceShape, h0, hf] at h1 h2
  constructor
  · show Cert.decPar lay (lay.pieces.get π).1 = _
    rw [h1]; exact parent_kindOf M Dt h hP hE hok hpc.kindR.1 sh
  · show (lay.pieces.get π).2.1.filterMap (Cert.decSlot (evenAug s lay) lay) = _
    rw [h2]
    simp only [List.filterMap_cons, decSlot_kindOf M Dt h hP hE hok hpc.kindR.1 sh, List.filterMap_nil]
    rfl

include hpc in
/-- **The nullary COPY piece of the strand of a shore**: parent the leg of the strand, no slots. -/
theorem copy0_shape (sh : Bool) (π : Fin lay.pieces.length) (h1 : (Q.tag π.val).1 = 1)
    (hf : (Q.tag π.val).2.1 = sh) :
    (Cert.alphaOf M Dt h hP hE lay).parent π = some (kindOf M Dt h hP hE hok hpc.kindR.1 sh) ∧
      (Cert.alphaOf M Dt h hP hE lay).sig π = [] := by
  obtain ⟨e1, e2⟩ := piece_shape hpc π
  simp only [Cert.pieceShape, h1, hf] at e1 e2
  constructor
  · show Cert.decPar lay (lay.pieces.get π).1 = _
    rw [e1]; exact parent_kindOf M Dt h hP hE hok hpc.kindR.1 sh
  · show (lay.pieces.get π).2.1.filterMap (Cert.decSlot (evenAug s lay) lay) = _
    rw [e2]; rfl

include hpc in
/-- **The strip piece of an oriented table letter on the strand of a shore**: parent the leg of the strand, slots the
remainder of the dual letter, the leg of the strand and the remainder of the letter. -/
theorem strip_shape (sh : Bool) (π : Fin lay.pieces.length) (h2 : (Q.tag π.val).1 = 2)
    (hf : (Q.tag π.val).2.1 = sh) :
    (Cert.alphaOf M Dt h hP hE lay).parent π = some (kindOf M Dt h hP hE hok hpc.kindR.1 sh) ∧
      ∃ o₁ o₂ : (evenAug s lay).Rem, o₁.val = Q.rem ((Q.tag π.val).2.2.1, !(Q.tag π.val).2.2.2) ∧
        o₂.val = Q.rem ((Q.tag π.val).2.2.1, (Q.tag π.val).2.2.2) ∧
        (Cert.alphaOf M Dt h hP hE lay).sig π =
          [.inr o₁, .inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh), .inr o₂] := by
  obtain ⟨e1, e2⟩ := piece_shape hpc π
  have hx := (hpc.strip π.val π.isLt h2).1
  have r1 := (hpc.rem _ hx (!(Q.tag π.val).2.2.2)).1
  have r2 := (hpc.rem _ hx (Q.tag π.val).2.2.2).1
  simp only [Cert.pieceShape, h2, hf] at e1 e2
  refine ⟨?_, ⟨_, r1⟩, ⟨_, r2⟩, rfl, rfl, ?_⟩
  · show Cert.decPar lay (lay.pieces.get π).1 = _
    rw [e1]; exact parent_kindOf M Dt h hP hE hok hpc.kindR.1 sh
  · show (lay.pieces.get π).2.1.filterMap (Cert.decSlot (evenAug s lay) lay) = _
    rw [e2]
    simp only [List.filterMap_cons, decSlot_rem r1, decSlot_rem r2, decSlot_kindOf M Dt h hP hE hok hpc.kindR.1 sh,
      List.filterMap_nil]
    rfl

omit M Dt h hP hE hok in
/-- The slot codes of a word of remainder letters decode to the remainders. -/
theorem filterMap_rems : ∀ w : SymPlGH.Record.Direct.Word, (∀ a ∈ w, Q.rem a < s.nrem) →
    ∃ os : List (evenAug s lay).Rem, os.map Fin.val = w.map Q.rem ∧
      (w.map fun a => 2 * Q.rem a + 1).filterMap (Cert.decSlot (evenAug s lay) lay) = os.map Sum.inr
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: w, hw => by
    obtain ⟨os, h1, h2⟩ := filterMap_rems w fun b hb => hw b (List.mem_cons_of_mem a hb)
    have ha := hw a List.mem_cons_self
    refine ⟨⟨Q.rem a, ha⟩ :: os, by rw [List.map_cons, h1]; rfl, ?_⟩
    simp only [List.map_cons, List.filterMap_cons, decSlot_rem ha, h2]

include hpc in
/-- **The piece of a decoder of a shore**: parent the leg of the strand of the shore, slots the remainders of the
letters of its word. -/
theorem decoder_shape (hRok : ∀ D ∈ R.decoders, ∀ a ∈ D.2.2.1, a.1 < R.letters.length) (sh : Bool)
    (π : Fin lay.pieces.length) (h3 : (Q.tag π.val).1 = 3) (hf : (Q.tag π.val).2.1 = sh) :
    (Cert.alphaOf M Dt h hP hE lay).parent π = some (kindOf M Dt h hP hE hok hpc.kindR.1 sh) ∧
      ∃ os : List (evenAug s lay).Rem,
        os.map Fin.val = (R.decoders.getD (Q.tag π.val).2.2.1 default).2.2.1.map Q.rem ∧
        (Cert.alphaOf M Dt h hP hE lay).sig π = os.map Sum.inr := by
  obtain ⟨e1, e2⟩ := piece_shape hpc π
  have hd := (hpc.dec π.val π.isLt h3).1
  have hw : ∀ a ∈ (R.decoders.getD (Q.tag π.val).2.2.1 default).2.2.1, Q.rem a < s.nrem := fun a ha =>
    (hpc.rem a.1 (hRok _ (decoder_mem hd) a ha) a.2).1
  simp only [Cert.pieceShape, h3, hf] at e1 e2
  obtain ⟨os, h1, h2⟩ := filterMap_rems _ hw
  refine ⟨?_, os, h1, ?_⟩
  · show Cert.decPar lay (lay.pieces.get π).1 = _
    rw [e1]; exact parent_kindOf M Dt h hP hE hok hpc.kindR.1 sh
  · show (lay.pieces.get π).2.1.filterMap (Cert.decSlot (evenAug s lay) lay) = _
    rw [e2]; exact h2

include hpc in
/-- **The counit piece of the strand of a shore**: a root corner with one slot, the leg of the strand. -/
theorem counit_shape (sh : Bool) (π : Fin lay.pieces.length) (h4 : (Q.tag π.val).1 = 4)
    (hf : (Q.tag π.val).2.1 = sh) :
    (Cert.alphaOf M Dt h hP hE lay).parent π = none ∧
      (Cert.alphaOf M Dt h hP hE lay).sig π = [.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh)] := by
  obtain ⟨e1, e2⟩ := piece_shape hpc π
  simp only [Cert.pieceShape, h4, hf] at e1 e2
  constructor
  · show Cert.decPar lay (lay.pieces.get π).1 = _
    rw [e1]
    rfl
  · show (lay.pieces.get π).2.1.filterMap (Cert.decSlot (evenAug s lay) lay) = _
    rw [e2]
    simp only [List.filterMap_cons, decSlot_kindOf M Dt h hP hE hok hpc.kindR.1 sh, List.filterMap_nil]
    rfl

/-! ### Nodes read through their slots -/

/-- **A node of a piece with a fill**, read through the slots: its state is the contraction of the flat tensor of the
piece with the slot matrix of the fill, the slots numbered row by row; its word and enumeration are those of the fill. -/
theorem exists_node (π : Fin lay.pieces.length)
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    (hS : (Cert.alphaOf M Dt h hP hE lay).sig π = S) {l : Option (Cert.alphaOf M Dt h hP hE lay).Kind}
    (hl : (Cert.alphaOf M Dt h hP hE lay).parent π = l) (f : PieceFill (Cert.alphaOf M Dt h hP hE lay) S) :
    ∃ (pt : PieceTree (Cert.alphaOf M Dt h hP hE lay) l) (ey : pt.Y ≃ f.Y),
      (∀ p y, pt.state (Cert.tensorOf M Dt h hP hE lay) p y =
        ∑ c : (Cert.alphaOf M Dt h hP hE lay).SigCol S,
          (evenAug s lay).mat A (Cert.pslot (lay.pieces.get π)) (((Cert.numOf M Dt h hP hE lay).sig S).idx c)
            (((Cert.numOf M Dt h hP hE lay).po l).idx p) * f.mat (Cert.tensorOf M Dt h hP hE lay) c (ey y)) ∧
      pt.bw (wordRem s lay) = f.bw (wordRem s lay) ∧
      ∀ y, ((pt.benc h (wordRem s lay) (fun _ => Equiv.refl _) y : Fin _) : ℕ) =
        (f.benc h (wordRem s lay) (fun _ => Equiv.refl _) (ey y) : ℕ) := by
  subst hS hl
  refine ⟨PieceTree.node (A := Cert.alphaOf M Dt h hP hE lay) π f, ?_⟩
  refine ⟨Equiv.refl f.Y, ?_, ?_, ?_⟩
  · intro p y
    rfl
  · rfl
  · intro y
    rfl

/-- **A marked node of a piece with a marked fill**, read through the slots. -/
theorem exists_mnode {mk : (Cert.alphaOf M Dt h hP hE lay).Kind} (π : Fin lay.pieces.length)
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    (hS : (Cert.alphaOf M Dt h hP hE lay).sig π = S) {l : Option (Cert.alphaOf M Dt h hP hE lay).Kind}
    (hl : (Cert.alphaOf M Dt h hP hE lay).parent π = l) (f : MFill (Cert.alphaOf M Dt h hP hE lay) mk S) :
    ∃ (pt : MTree (Cert.alphaOf M Dt h hP hE lay) mk l) (eb : pt.Yb ≃ f.Yb) (ea : pt.Ya ≃ f.Ya),
      (∀ p yb m ya, pt.state (Cert.tensorOf M Dt h hP hE lay) p (yb, (m, ya)) =
        ∑ c : (Cert.alphaOf M Dt h hP hE lay).SigCol S,
          (evenAug s lay).mat A (Cert.pslot (lay.pieces.get π)) (((Cert.numOf M Dt h hP hE lay).sig S).idx c)
            (((Cert.numOf M Dt h hP hE lay).po l).idx p) *
            f.mat (Cert.tensorOf M Dt h hP hE lay) c (eb yb, (m, ea ya))) ∧
      pt.bwB (wordRem s lay) = f.bwB (wordRem s lay) ∧ pt.bwA (wordRem s lay) = f.bwA (wordRem s lay) ∧
      (∀ y, ((pt.encB h (wordRem s lay) (fun _ => Equiv.refl _) y : Fin _) : ℕ) =
        (f.encB h (wordRem s lay) (fun _ => Equiv.refl _) (eb y) : ℕ)) ∧
      ∀ y, ((pt.encA h (wordRem s lay) (fun _ => Equiv.refl _) y : Fin _) : ℕ) =
        (f.encA h (wordRem s lay) (fun _ => Equiv.refl _) (ea y) : ℕ) := by
  subst hS hl
  refine ⟨MTree.node (A := Cert.alphaOf M Dt h hP hE lay) (mk := mk) π f, ?_⟩
  refine ⟨Equiv.refl f.Yb, Equiv.refl f.Ya, ?_, ?_, ?_, ?_, ?_⟩
  · intro p yb m ya
    rfl
  · rfl
  · rfl
  · intro y
    rfl
  · intro y
    rfl

end Pieces

end SymPlGH.Decision.Even.Open
