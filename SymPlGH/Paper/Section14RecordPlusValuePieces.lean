module

public import SymPlGH.Paper.Section14RecordPlusValueLaws
public import SymPlGH.Paper.Section14RecordPlusValueOps2
public import SymPlGH.Paper.Section14RecordPlusClose

/-!
# The pieces of the expansion denote their values

Over the program of the expansion, when its words are in the listed letters of the datum, the listed letters have
the dimensions `dimE`, and the cups and pairings of the datum are genuine (`PieceHyps`): the identity of a list of
ports denotes the identity of its word (`cden_idPorts`), the cup and the pairing of a list of ports the cup and the
pairing of its word (`cden_cupPorts`, `cden_capPorts`), the readers of a local tensor the identity (`cden_readsAt`), a
local tensor with its readers its coupon (`cden_wrapOcc`), and the crossings of a colour letter with ports the values
`crossLeftV`, `crossRightV` of their words (`cden_crossLeft`, `cden_crossRight`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (dimE : ℕ → ℕ)

/-- **The hypotheses on the pieces**: the words of the program of the expansion are in the listed letters, the listed
letters have the dimensions `dimE`, the strings of the letters of the kit are in the listed letters and spelled in the
old letters, and the cups and pairings of the datum are genuine. -/
structure PieceHyps : Prop where
  listed : Cat.WordsListed ws
  fits : ∀ a ∈ Cat.letters, P.R.letterDim (P.X.letterOf a) = dimE a.1
  wl : ∀ a, ∀ x ∈ Cat.wl a, x ∈ Cat.letters
  old : ∀ a, ∀ x ∈ Cat.wl a, x.1 ∈ Cat.oldNames
  turns : GenuineTurns P.R.letterDim P.matC P.X dimE

/-- A word in the listed letters of the datum. -/
def PlusCatalogue.Listed (W : Word) : Prop := ∀ a ∈ W, a ∈ Cat.letters

variable {Cat ws dimE}

namespace PlusCatalogue

@[simp] theorem listed_nil : Cat.Listed [] := fun _ h => absurd h List.not_mem_nil

@[simp] theorem listed_append {A B : Word} : Cat.Listed (A ++ B) ↔ Cat.Listed A ∧ Cat.Listed B := by
  unfold Listed
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

@[simp] theorem listed_cons {a : Letter} {A : Word} : Cat.Listed (a :: A) ↔ a ∈ Cat.letters ∧ Cat.Listed A := by
  unfold Listed
  simp

@[simp] theorem listed_dual {A : Word} : Cat.Listed (WordNode.dualWord A) ↔ Cat.Listed A := by
  unfold Listed
  constructor
  · intro h a ha
    have := Cat.letters_dual _ (h (a.1, !a.2) (by
      simp only [WordNode.dualWord, List.mem_map, List.mem_reverse]
      exact ⟨a, ha, rfl⟩))
    simpa using this
  · intro h a ha
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact Cat.letters_dual _ (h b hb)

@[simp] theorem colourLetter_listed (s c : Bool) : Cat.colourLetter s c ∈ Cat.letters := Cat.colourLetter_mem s c

end PlusCatalogue

theorem PieceHyps.port (h : PieceHyps Cat ws dimE) (p : ℕ × Bool) : Cat.Listed (portWordAt (Cat.plusProgram ws) p) :=
  PlusCatalogue.portWordAt_listed h.listed p

theorem PieceHyps.dfits (h : PieceHyps Cat ws dimE) {W : Word} (hW : Cat.Listed W) : DFits dimE P W :=
  fun a ha => h.fits a (hW a ha)

/-- The word of a list of ports. -/
def PlusCatalogue.pws (ws : WordProgram) (ps : List (ℕ × Bool)) : Word :=
  ps.flatMap (portWordAt (Cat.plusProgram ws))

theorem PieceHyps.pws (h : PieceHyps Cat ws dimE) (ps : List (ℕ × Bool)) : Cat.Listed (Cat.pws ws ps) := by
  induction ps with
  | nil => simp [PlusCatalogue.pws]
  | cons p ps ih =>
      simp only [PlusCatalogue.pws, List.flatMap_cons, PlusCatalogue.listed_append] at ih ⊢
      exact ⟨h.port p, ih⟩

theorem pws_cons (p : ℕ × Bool) (ps : List (ℕ × Bool)) :
    Cat.pws ws (p :: ps) = portWordAt (Cat.plusProgram ws) p ++ Cat.pws ws ps := by
  simp [PlusCatalogue.pws]

theorem pws_dualPorts (ps : List (ℕ × Bool)) : Cat.pws ws (dualPorts ps) = WordNode.dualWord (Cat.pws ws ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      rw [pws_cons, WordNode.dualWord_append, ← ih]
      simp only [PlusCatalogue.pws, dualPorts, List.reverse_cons, List.map_append, List.flatMap_append,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [portWordAt_flip]

theorem word_emptyPort : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = [] := by
  simp [portWordAt, Cat.word_emptyAddr ws]

/-! ## Identities, cups and pairings of lists of ports -/

theorem cden_idPorts (h : PieceHyps Cat ws dimE) :
    ∀ ps : List (ℕ × Bool), CDen (Cat.plusProgram ws) (Cat.idPorts ws ps) (NVal.idOn (Cat.pws ws ps))
  | [] => by
      have := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.emptyAddr ws, false)
      rw [word_emptyPort] at this
      exact this
  | [p] => by
      have := cden_identity (P := P) (pw := Cat.plusProgram ws) p
      have e : Cat.pws ws [p] = portWordAt (Cat.plusProgram ws) p := by simp [PlusCatalogue.pws]
      rw [e]; exact this
  | p :: q :: ps => by
      show CDen _ (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) _
      have h1 := cden_tensor (cden_identity (P := P) (pw := Cat.plusProgram ws) p) (cden_idPorts h (q :: ps))
      refine h1.of_eqOn (dimE := dimE) (tensor_idOn_eqOn _ _ |>.trans ?_) ?_ ?_
      · rw [← pws_cons]; exact NVal.EqOn.refl _
      · exact h.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, h.port p, h.pws (q :: ps)])
      · exact h.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, h.port p, h.pws (q :: ps)])

theorem cden_cupPorts (h : PieceHyps Cat ws dimE) :
    ∀ ps : List (ℕ × Bool), CDen (Cat.plusProgram ws) (Cat.cupPorts ws ps) (NVal.cupOf (Cat.pws ws ps))
  | [] => by
      have := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.emptyAddr ws, false)
      rw [word_emptyPort] at this
      refine this.of_eqOn (dimE := dimE) ⟨rfl, rfl, fun o i ho hi => ?_⟩ (h.dfits (by simp [NVal.idOn]))
        (h.dfits (by simp [NVal.idOn]))
      change Valid _ [] o at ho
      change Valid _ [] i at hi
      obtain rfl := valid_nil_iff.mp ho
      obtain rfl := valid_nil_iff.mp hi
      rfl
  | [p] => by
      have := cden_cup (pw := Cat.plusProgram ws) h.turns p (h.dfits (h.port p))
      have e : Cat.pws ws [p] = portWordAt (Cat.plusProgram ws) p := by simp [PlusCatalogue.pws]
      rw [e]; exact this
  | p :: q :: ps => by
      show CDen _ (.comp (.cup p) (.tensor (.identity p) (.tensor (Cat.cupPorts ws (q :: ps))
        (.identity (p.1, !p.2))))) _
      set Y := portWordAt (Cat.plusProgram ws) p
      set Z := Cat.pws ws (q :: ps)
      have hY := h.port p
      have hZ := h.pws (q :: ps)
      have hid' := cden_identity (P := P) (pw := Cat.plusProgram ws) (p.1, !p.2)
      rw [portWordAt_flip] at hid'
      have h1 := cden_comp (dimE := dimE) (cden_cup (pw := Cat.plusProgram ws) h.turns p (h.dfits hY))
        (cden_tensor (cden_identity (P := P) (pw := Cat.plusProgram ws) p)
          (cden_tensor (cden_cupPorts h (q :: ps)) hid'))
        (by simp [NVal.cupOf, NVal.tensor, NVal.idOn]) (h.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, NVal.capOf, hY, hZ, h.port p, h.pws (q :: ps)]))
      refine h1.of_eqOn (dimE := dimE) ?_ (h.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, NVal.capOf, hY, hZ, h.port p, h.pws (q :: ps)])) (h.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, NVal.capOf, hY, hZ, h.port p, h.pws (q :: ps)]))
      rw [pws_cons]
      exact ((insertOut_eqOn dimE (NVal.cupOf Z) (NVal.cupOf Y) Y (WordNode.dualWord Y) rfl rfl).symm).trans
        (cupOf_append_eqOn Y Z).symm

theorem cden_capPorts (h : PieceHyps Cat ws dimE) :
    ∀ ps : List (ℕ × Bool), CDen (Cat.plusProgram ws) (Cat.capPorts ws ps) (NVal.capOf (Cat.pws ws ps))
  | [] => by
      have := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.emptyAddr ws, false)
      rw [word_emptyPort] at this
      refine this.of_eqOn (dimE := dimE) ⟨rfl, rfl, fun o i ho hi => ?_⟩ (h.dfits (by simp [NVal.idOn]))
        (h.dfits (by simp [NVal.idOn]))
      change Valid _ [] o at ho
      change Valid _ [] i at hi
      obtain rfl := valid_nil_iff.mp ho
      obtain rfl := valid_nil_iff.mp hi
      rfl
  | [p] => by
      have := cden_cap (pw := Cat.plusProgram ws) h.turns p (h.dfits (h.port p))
      have e : Cat.pws ws [p] = portWordAt (Cat.plusProgram ws) p := by simp [PlusCatalogue.pws]
      rw [e]; exact this
  | p :: q :: ps => by
      show CDen _ (.comp (.tensor (Cat.idPorts ws (dualPorts (q :: ps))) (.tensor (.cap p)
        (Cat.idPorts ws (q :: ps)))) (Cat.capPorts ws (q :: ps))) _
      set Y := portWordAt (Cat.plusProgram ws) p
      set Z := Cat.pws ws (q :: ps)
      have hY := h.port p
      have hZ := h.pws (q :: ps)
      have hd := cden_idPorts h (dualPorts (q :: ps))
      rw [pws_dualPorts] at hd
      have h1 := cden_comp (dimE := dimE)
        (cden_tensor hd (cden_tensor (cden_cap (pw := Cat.plusProgram ws) h.turns p (h.dfits hY))
          (cden_idPorts h (q :: ps))))
        (cden_capPorts h (q :: ps))
        (by simp [NVal.capOf, NVal.tensor, NVal.idOn]) (h.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, NVal.capOf, hY, hZ, h.port p, h.pws (q :: ps)]))
      refine h1.of_eqOn (dimE := dimE) ?_ (h.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, NVal.capOf, hY, hZ, h.port p, h.pws (q :: ps)]))
        (h.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, NVal.capOf, hY, hZ, h.port p, h.pws (q :: ps)]))
      rw [pws_cons]
      exact (capOf_append_eqOn Y Z).symm

/-! ## The strings of the crossings -/

@[simp] theorem dual_colourTrue (s : Bool) :
    WordNode.dualWord [Cat.colourLetter s true] = [Cat.colourLetter s false] := by
  simp [WordNode.dualWord, PlusCatalogue.colourLetter]

@[simp] theorem dual_colour (s : Bool) :
    WordNode.dualWord [Cat.colour s] = [Cat.colourLetter s true] := by
  simp [WordNode.dualWord, PlusCatalogue.colourLetter]

@[simp] theorem dual_colourFalse (s : Bool) :
    WordNode.dualWord [Cat.colourLetter s false] = [Cat.colourLetter s true] := by
  simp [WordNode.dualWord, PlusCatalogue.colourLetter]

theorem colourLetter_false (s : Bool) : Cat.colourLetter s false = Cat.colour s := by
  simp [PlusCatalogue.colourLetter]

theorem idPortsV_src : ∀ Ys : List Word, (idPortsV Ys).src = Ys.flatten
  | [] => rfl
  | [Y] => by simp [idPortsV, NVal.idOn]
  | Y :: Z :: Ys => by
      show Y ++ (idPortsV (Z :: Ys)).src = _
      rw [idPortsV_src (Z :: Ys)]; simp

theorem idPortsV_tgt : ∀ Ys : List Word, (idPortsV Ys).tgt = Ys.flatten
  | [] => rfl
  | [Y] => by simp [idPortsV, NVal.idOn]
  | Y :: Z :: Ys => by
      show Y ++ (idPortsV (Z :: Ys)).tgt = _
      rw [idPortsV_tgt (Z :: Ys)]; simp

theorem crossLeft1V_src (s c : Bool) (Y : Word) :
    (Cat.crossLeft1V s c Y).src = Y ++ [Cat.colourLetter s c] := rfl

theorem crossRight1V_src (s c : Bool) (Y : Word) :
    (Cat.crossRight1V dimE s c Y).src = Cat.colourLetter s c :: Y := by
  simp [PlusCatalogue.crossRight1V, PlusCatalogue.crossPinvV, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf]

/-! ## The crossing with one string -/

theorem tensor_idOn_nil_left {d : ℕ → ℕ} (x : NVal) : NVal.EqOn d (NVal.tensor (NVal.idOn []) x) x := by
  refine ⟨rfl, rfl, fun o i _ _ => ?_⟩
  show (if o.take 0 = i.take 0 then (1 : ℂ) else 0) * x.f (o.drop 0) (i.drop 0) = x.f o i
  simp

theorem tensor_idOn_nil_right {d : ℕ → ℕ} (x : NVal) : NVal.EqOn d (NVal.tensor x (NVal.idOn [])) x := by
  refine ⟨by simp [NVal.tensor, NVal.idOn], by simp [NVal.tensor, NVal.idOn], fun o i ho hi => ?_⟩
  change Valid d (x.tgt ++ []) o at ho
  change Valid d (x.src ++ []) i at hi
  have lo := valid_length ho
  have li := valid_length hi
  simp only [List.append_nil] at lo li
  show x.f (o.take x.tgt.length) (i.take x.src.length) *
    (if o.drop x.tgt.length = i.drop x.src.length then (1 : ℂ) else 0) = x.f o i
  rw [← lo, ← li, List.take_length, List.take_length, List.drop_length, List.drop_length]
  simp

theorem comp_idOn_right' {d : ℕ → ℕ} (x : NVal) {U : Word} (h : x.tgt = U) :
    NVal.EqOn d (NVal.comp d x (NVal.idOn U)) x := by
  subst h; exact comp_idOn_right x

theorem comp_idOn_left' {d : ℕ → ℕ} (x : NVal) {U : Word} (h : x.src = U) :
    NVal.EqOn d (NVal.comp d (NVal.idOn U) x) x := by
  subst h; exact comp_idOn_left x

theorem crossLeft1V_tgt (s c : Bool) (Y : Word) :
    (Cat.crossLeft1V s c Y).tgt = Cat.colourLetter s c :: Y := rfl

theorem crossRight1V_tgt (s c : Bool) (Y : Word) :
    (Cat.crossRight1V dimE s c Y).tgt = Y ++ [Cat.colourLetter s c] := by
  simp [PlusCatalogue.crossRight1V, PlusCatalogue.crossPinvV, NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf]

theorem crossLeftRevV_src (s c : Bool) : ∀ Zs : List Word,
    (Cat.crossLeftRevV dimE s c Zs).src = Zs.reverse.flatten ++ [Cat.colourLetter s c]
  | [] => rfl
  | Y :: rest => by
      show (idPortsV rest.reverse).src ++ (Cat.crossLeft1V s c Y).src = _
      rw [idPortsV_src, crossLeft1V_src]; simp

theorem crossLeftRevV_tgt (s c : Bool) : ∀ Zs : List Word,
    (Cat.crossLeftRevV dimE s c Zs).tgt = Cat.colourLetter s c :: Zs.reverse.flatten
  | [] => rfl
  | Y :: rest => by
      show (Cat.crossLeftRevV dimE s c rest).tgt ++ Y = _
      rw [crossLeftRevV_tgt s c rest]; simp

theorem crossRightV_src (s c : Bool) : ∀ Ys : List Word,
    (Cat.crossRightV dimE s c Ys).src = Cat.colourLetter s c :: Ys.flatten
  | [] => rfl
  | Y :: Ys => by
      show (Cat.crossRight1V dimE s c Y).src ++ (idPortsV Ys).src = _
      rw [crossRight1V_src, idPortsV_src]; simp

theorem crossRightV_tgt (s c : Bool) : ∀ Ys : List Word,
    (Cat.crossRightV dimE s c Ys).tgt = Ys.flatten ++ [Cat.colourLetter s c]
  | [] => rfl
  | Y :: Ys => by
      show Y ++ (Cat.crossRightV dimE s c Ys).tgt = _
      rw [crossRightV_tgt s c Ys]; simp

/-- **The crossing from the right with one string** is the crossing of its word. -/
theorem crossLeftV_single (s c : Bool) (Y : Word) :
    NVal.EqOn dimE (Cat.crossLeftV dimE s c [Y]) (Cat.crossLeft1V s c Y) := by
  show NVal.EqOn dimE (NVal.comp dimE (NVal.tensor (idPortsV []) (Cat.crossLeft1V s c Y))
    (NVal.tensor (NVal.idOn [Cat.colourLetter s c]) (NVal.idOn Y))) _
  refine (NVal.EqOn.comp (tensor_idOn_nil_left _) (tensor_idOn_eqOn _ _) ?_).trans
    (comp_idOn_right' _ (crossLeft1V_tgt s c Y))
  simp [NVal.tensor, NVal.idOn, idPortsV, crossLeft1V_tgt]

/-- **The crossing from the left with one string** is the crossing of its word. -/
theorem crossRightV_single (s c : Bool) (Y : Word) :
    NVal.EqOn dimE (Cat.crossRightV dimE s c [Y]) (Cat.crossRight1V dimE s c Y) := by
  show NVal.EqOn dimE (NVal.comp dimE (NVal.tensor (Cat.crossRight1V dimE s c Y) (idPortsV []))
    (NVal.tensor (NVal.idOn Y) (NVal.idOn [Cat.colourLetter s c]))) _
  refine (NVal.EqOn.comp (tensor_idOn_nil_right _) (tensor_idOn_eqOn _ _) ?_).trans
    (comp_idOn_right' _ (crossRight1V_tgt s c Y))
  simp [NVal.tensor, NVal.idOn, idPortsV, crossRight1V_tgt]

/-! ## The crossings of ports -/

theorem word_colourPort (s c : Bool) :
    portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s c) = [Cat.colourLetter s c] := by
  simp [PlusCatalogue.colourPort, portWordAt, Cat.word_leafAddr ws _ (Cat.colourLetter_mem s c)]

theorem word_portNode {q : ℕ} (hq : q < Cat.n1 ws) (b : Bool) :
    (Cat.plusProgram ws).word (Cat.portNode ws q b) = portWordAt (Cat.plusProgram ws) (q, b) := by
  cases b
  · rfl
  · simp [PlusCatalogue.portNode, portWordAt, Cat.word_dualAddr ws q hq]


theorem portOK_flip {p : ℕ × Bool} (hp : Cat.PortOK ws p) : Cat.PortOK ws (p.1, !p.2) := by
  refine ⟨hp.1, fun a ha => ?_⟩
  rw [portWordAt_flip] at ha
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact hp.2 b hb

/-- **The crossing at a port.** -/
theorem cden_crossP (h : PieceHyps Cat ws dimE) (s : Bool) {p : ℕ × Bool} (hp : Cat.PortOK ws p) :
    CDen (Cat.plusProgram ws) (Cat.crossProgram ws s false p) (Cat.passV s false (portWordAt (Cat.plusProgram ws) p)) := by
  have e1 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s false true, false) =
      portWordAt (Cat.plusProgram ws) p ++ [Cat.colourLetter s false] := by
    show (Cat.plusProgram ws).word _ = _
    rw [Cat.word_catAddr ws p.1 hp.1, if_pos rfl, word_portNode hp.1]
  have e2 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s false false, false) =
      Cat.colourLetter s false :: portWordAt (Cat.plusProgram ws) p := by
    show (Cat.plusProgram ws).word _ = _
    rw [Cat.word_catAddr ws p.1 hp.1, if_neg (by simp), word_portNode hp.1]
  have hs : (P.X.table Cat.crossLabel (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s false true, false))
      (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s false false, false))).isSome := by
    rw [e1, e2]
    have := Cat.cross_some s _ hp.2
    simpa [PlusCatalogue.colourLetter] using this
  have := cden_table (P := P) (pw := Cat.plusProgram ws) Cat.crossLabel _ _ hs
  rw [e1, e2] at this
  exact this

/-- **The crossing from the left at a port**: the cup, the crossing at the dual port, the pairing. -/
theorem cden_crossPinv (h : PieceHyps Cat ws dimE) (s : Bool) {p : ℕ × Bool} (hp : Cat.PortOK ws p) :
    CDen (Cat.plusProgram ws) (Cat.crossPinv ws s false p)
      (Cat.crossPinvV dimE s false (portWordAt (Cat.plusProgram ws) p)) := by
  have hY := h.port p
  have hA := word_colourPort (Cat := Cat) (ws := ws) s false
  have iA := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s false)
  rw [hA] at iA
  have iY := cden_identity (P := P) (pw := Cat.plusProgram ws) p
  have cP := cden_crossP h s (p := (p.1, !p.2)) (portOK_flip hp)
  rw [portWordAt_flip] at cP
  have c1 := cden_tensor (cden_cup (pw := Cat.plusProgram ws) h.turns p (h.dfits hY)) (cden_tensor iA iY)
  have c2 := cden_tensor iY (cden_tensor cP iY)
  have c3 := cden_tensor iY (cden_tensor iA (cden_cap (pw := Cat.plusProgram ws) h.turns p (h.dfits hY)))
  have c23 := cden_comp (dimE := dimE) c2 c3
    (by simp [NVal.tensor, NVal.idOn, NVal.capOf, PlusCatalogue.passV, tableVal])
    (h.dfits (by simp [NVal.tensor, NVal.idOn, PlusCatalogue.passV, tableVal, hY]))
  exact cden_comp (dimE := dimE) c1 c23
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, PlusCatalogue.passV, tableVal])
    (h.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hY]))

theorem cden_crossLeft1 (h : PieceHyps Cat ws dimE) (s : Bool) {p : ℕ × Bool} (hp : Cat.PortOK ws p) :
    CDen (Cat.plusProgram ws) (Cat.crossLeft1 ws s false p)
      (Cat.crossLeft1V s false (portWordAt (Cat.plusProgram ws) p)) :=
  cden_crossP h s hp

theorem cden_crossRight1 (h : PieceHyps Cat ws dimE) (s : Bool) {p : ℕ × Bool} (hp : Cat.PortOK ws p) :
    CDen (Cat.plusProgram ws) (Cat.crossRight1 ws s false p)
      (Cat.crossRight1V dimE s false (portWordAt (Cat.plusProgram ws) p)) :=
  cden_crossPinv h s hp

theorem idPortsV_eqOn {d : ℕ → ℕ} : ∀ Ys : List Word, NVal.EqOn d (idPortsV Ys) (NVal.idOn Ys.flatten)
  | [] => NVal.EqOn.refl _
  | [Y] => by simpa [idPortsV] using NVal.EqOn.refl (d := d) (NVal.idOn Y)
  | Y :: Z :: Ys => by
      show NVal.EqOn d (NVal.tensor (NVal.idOn Y) (idPortsV (Z :: Ys))) _
      refine (NVal.EqOn.tensor (NVal.EqOn.refl _) (idPortsV_eqOn (Z :: Ys))).trans ?_
      simpa using tensor_idOn_eqOn (d := d) Y (Z :: Ys).flatten

theorem pws_eq (ps : List (ℕ × Bool)) : Cat.pws ws ps = (ps.map (portWordAt (Cat.plusProgram ws))).flatten := by
  simp [PlusCatalogue.pws, List.flatMap]

theorem cden_idPortsV (h : PieceHyps Cat ws dimE) (ps : List (ℕ × Bool)) :
    CDen (Cat.plusProgram ws) (Cat.idPorts ws ps) (idPortsV (ps.map (portWordAt (Cat.plusProgram ws)))) := by
  have := cden_idPorts h ps
  rw [pws_eq] at this
  exact this.of_eqOn (dimE := dimE) (idPortsV_eqOn _).symm (h.dfits (by rw [← pws_eq]; exact h.pws ps))
    (h.dfits (by rw [← pws_eq]; exact h.pws ps))

theorem cden_crossLeftRev (h : PieceHyps Cat ws dimE) (s : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.PortOK ws p) →
      CDen (Cat.plusProgram ws) (Cat.crossLeftRev ws s false ps)
        (Cat.crossLeftRevV dimE s false (ps.map (portWordAt (Cat.plusProgram ws))))
  | [], _ => by
      have := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s false)
      rw [word_colourPort] at this
      exact this
  | q :: rest, hb => by
      have hq := hb q List.mem_cons_self
      have hr : ∀ p ∈ rest, Cat.PortOK ws p := fun p hp => hb p (List.mem_cons_of_mem _ hp)
      have i1 := cden_idPortsV h rest.reverse
      rw [List.map_reverse] at i1
      have c1 := cden_tensor i1 (cden_crossLeft1 h s hq)
      have c2 := cden_tensor (cden_crossLeftRev h s rest hr) (cden_identity (P := P) (pw := Cat.plusProgram ws) q)
      have hY := h.port q
      have hR : Cat.Listed (rest.map (portWordAt (Cat.plusProgram ws))).reverse.flatten := by
        rw [← List.map_reverse, ← pws_eq]; exact h.pws _
      exact cden_comp (dimE := dimE) c1 c2
        (by simp [NVal.tensor, NVal.idOn, idPortsV_tgt, crossLeft1V_tgt, crossLeftRevV_src])
        (h.dfits (by simp [NVal.tensor, idPortsV_tgt, crossLeft1V_tgt, hY, hR]))

theorem cden_crossLeft (h : PieceHyps Cat ws dimE) (s : Bool) (ps : List (ℕ × Bool))
    (hb : ∀ p ∈ ps, Cat.PortOK ws p) :
    CDen (Cat.plusProgram ws) (Cat.crossLeft ws s false ps)
      (Cat.crossLeftV dimE s false (ps.map (portWordAt (Cat.plusProgram ws)))) := by
  have := cden_crossLeftRev h s ps.reverse (fun p hp => hb p (List.mem_reverse.mp hp))
  rw [List.map_reverse] at this
  exact this

theorem cden_crossRight (h : PieceHyps Cat ws dimE) (s : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.PortOK ws p) →
      CDen (Cat.plusProgram ws) (Cat.crossRight ws s false ps)
        (Cat.crossRightV dimE s false (ps.map (portWordAt (Cat.plusProgram ws))))
  | [], _ => by
      have := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s false)
      rw [word_colourPort] at this
      exact this
  | q :: rest, hb => by
      have hq := hb q List.mem_cons_self
      have hr : ∀ p ∈ rest, Cat.PortOK ws p := fun p hp => hb p (List.mem_cons_of_mem _ hp)
      have c1 := cden_tensor (cden_crossRight1 h s hq) (cden_idPortsV h rest)
      have c2 := cden_tensor (cden_identity (P := P) (pw := Cat.plusProgram ws) q) (cden_crossRight h s rest hr)
      have hY := h.port q
      have hR : Cat.Listed (rest.map (portWordAt (Cat.plusProgram ws))).flatten := by
        rw [← pws_eq]; exact h.pws _
      exact cden_comp (dimE := dimE) c1 c2
        (by simp [NVal.tensor, NVal.idOn, idPortsV_tgt, crossRight1V_tgt, crossRightV_src])
        (h.dfits (by simp [NVal.tensor, idPortsV_tgt, crossRight1V_tgt, hY, hR]))

end SymPlGH.Paper.Section14Record
