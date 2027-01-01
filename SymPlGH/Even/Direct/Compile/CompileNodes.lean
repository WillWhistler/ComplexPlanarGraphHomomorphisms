module

public import SymPlGH.Even.Direct.Compile.CompileRotate

/-!
# Node states of a drawing during the planar elimination

See Section 14.

A node of the elimination is a row of ports (a ribbon and whether the port reads its word or the dual
word, in rotation order) with a compressed expression of a state of the concatenated port words. The
ribbon `e` reads the word at the address `addr e` of the word program. A node **represents** a
function `V` of the assignments of the ribbons (`NodeRep`) when its expression denotes a state `F`
with `F` at the colours of the row equal to `V` on assignments valid on the row.

Three operations keep the represented function:
* `rotNode`: the first port moves to the end (`nodeRep_rotNode`, by the snake `wdenotes_rotateExpr`);
* `tensorNode`: two nodes side by side represent the product (`nodeRep_tensorNode`);
* `capNode`: the two first ports, the two ends of one ribbon, are joined by a genuine cap; the
  ribbon is summed (`nodeRep_capNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

section Rows

variable (ws : WordProgram) (addr : ℕ → ℕ)

/-- The address and orientation read at a port. -/
def portAt (p : ℕ × Bool) : ℕ × Bool := (addr p.1,p.2)

/-- The word of a row of ports. -/
def rowWord (row : List (ℕ × Bool)) : Word := row.flatMap fun p => portWordAt ws (portAt addr p)

/-- The word of a ribbon. -/
def ribbonWord (e : ℕ) : Word := ws.word (addr e)

/-- The colours of a row of ports at an assignment of the ribbons (a dual port reads the reversed
list, `portColour`). -/
def rowColour (row : List (ℕ × Bool)) (col : ℕ → List ℕ) : List ℕ := row.flatMap (portColour col)

/-- The row word of the empty row is empty. -/
@[simp] theorem rowWord_nil : rowWord ws addr [] = [] := rfl
/-- The row word of a row headed by a port starts with the port word. -/
@[simp] theorem rowWord_cons (p : ℕ × Bool) (row : List (ℕ × Bool)) :
    rowWord ws addr (p :: row) = portWordAt ws (portAt addr p) ++ rowWord ws addr row := rfl
/-- The row word of a concatenation is the concatenation of the row words. -/
@[simp] theorem rowWord_append (r r' : List (ℕ × Bool)) :
    rowWord ws addr (r ++ r') = rowWord ws addr r ++ rowWord ws addr r' := by simp [rowWord]
/-- The colouring of the empty row is empty. -/
@[simp] theorem rowColour_nil (col : ℕ → List ℕ) : rowColour [] col = [] := rfl
/-- The colouring of a row headed by a port starts with the colour of the port. -/
@[simp] theorem rowColour_cons (p : ℕ × Bool) (row : List (ℕ × Bool)) (col : ℕ → List ℕ) :
    rowColour (p :: row) col = portColour col p ++ rowColour row col := rfl
/-- The colouring of a concatenation is the concatenation of the colourings. -/
@[simp] theorem rowColour_append (r r' : List (ℕ × Bool)) (col : ℕ → List ℕ) :
    rowColour (r ++ r') col = rowColour r col ++ rowColour r' col := by simp [rowColour]

/-- The port word at the address of a port is the port word of its ribbon word. -/
theorem portWordAt_portAt (p : ℕ × Bool) :
    portWordAt ws (portAt addr p) = portWord (ribbonWord ws addr) p := rfl

variable (D : ℕ → ℕ)

/-- An assignment of the ribbons is valid on a row. -/
def RowValid (row : List (ℕ × Bool)) (col : ℕ → List ℕ) : Prop :=
  ∀ p ∈ row, Valid D (ribbonWord ws addr p.1) (col p.1)

variable {ws addr D}

/-- A concatenated row is valid exactly when both parts are. -/
theorem rowValid_append {r r' : List (ℕ × Bool)} {col : ℕ → List ℕ} :
    RowValid ws addr D (r ++ r') col ↔ RowValid ws addr D r col ∧ RowValid ws addr D r' col := by
  simp only [RowValid, List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp),fun p hp => h p (Or.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

/-- A valid colouring of a ribbon gives a valid colouring of its port word. -/
theorem valid_portColourAt {p : ℕ × Bool} {col : ℕ → List ℕ} (h : Valid D (ribbonWord ws addr p.1) (col p.1)) :
    Valid D (portWordAt ws (portAt addr p)) (portColour col p) := by
  obtain ⟨e,b⟩ := p
  cases b
  · exact h
  · exact valid_reverse h

/-- A valid row colouring is a valid assignment of the row word. -/
theorem valid_rowColour : ∀ {row : List (ℕ × Bool)} {col : ℕ → List ℕ}, RowValid ws addr D row col →
    Valid D (rowWord ws addr row) (rowColour row col)
  | [], _, _ => List.Forall₂.nil
  | p :: _, _, h => List.rel_append (valid_portColourAt (h p List.mem_cons_self))
      (valid_rowColour fun q hq => h q (List.mem_cons_of_mem p hq))

/-- A valid row colouring has the length of the row word. -/
theorem length_rowColour {row : List (ℕ × Bool)} {col : ℕ → List ℕ} (h : RowValid ws addr D row col) :
    (rowColour row col).length = (rowWord ws addr row).length :=
  (valid_rowColour h).length

/-- A row avoids a ribbon. -/
def Avoids (row : List (ℕ × Bool)) (e : ℕ) : Prop := ∀ p ∈ row, p.1 ≠ e

/-- Updating the colouring of a ribbon the row avoids does not change the row colouring. -/
theorem rowColour_update {row : List (ℕ × Bool)} {e : ℕ} (h : Avoids row e) (col : ℕ → List ℕ) (l : List ℕ) :
    rowColour row (Function.update col e l) = rowColour row col := by
  unfold rowColour
  refine List.flatMap_congr fun p hp => ?_
  simp only [portColour, Function.update_of_ne (h p hp)]

end Rows

section Nodes

variable {n : ℕ} {S : CouponSignature n}

/-- The identity of a row (the empty row reads the address `e0`). -/
def idRow (e0 : ℕ) (addr : ℕ → ℕ) : List (ℕ × Bool) → CExpr S
  | [] => .identity (e0,false)
  | p :: row => .tensor (.identity (portAt addr p)) (idRow e0 addr row)

/-- The first port moves to the end. -/
def rotNode (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr S) : CExpr S :=
  rotateExpr (portAt addr p) c (idRow e0 addr row)

/-- The cap on the two first ports `p`, `p'` (the two ends of one ribbon). -/
def capNode (e0 : ℕ) (addr : ℕ → ℕ) (p' : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr S) : CExpr S :=
  .comp c (.tensor (.cap (portAt addr p')) (idRow e0 addr row))

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {ws : WordProgram} {D : ℕ → ℕ} {addr : ℕ → ℕ} {e0 : ℕ}

/-- The letters of the ribbons fit the table, in both orientations. -/
def RowFits (dim : Fin n → ℕ) (X : CompressedExpansion S) (ws : WordProgram) (D : ℕ → ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) : Prop :=
  ∀ p ∈ row, Fits dim X.letterOf D (portWordAt ws (portAt addr p)) ∧
    Fits dim X.letterOf D (portWordAt ws (portAt addr (p.1,!p.2)))

/-- The row word of a fitting row fits. -/
theorem RowFits.word {row : List (ℕ × Bool)} (h : RowFits dim X ws D addr row) :
    Fits dim X.letterOf D (rowWord ws addr row) := by
  intro a ha
  simp only [rowWord, List.mem_flatMap] at ha
  obtain ⟨p,hp,ha⟩ := ha
  exact (h p hp).1 a ha

/-- A row whose ports all lie in a fitting row fits. -/
theorem RowFits.sub {row row' : List (ℕ × Bool)} (h : RowFits dim X ws D addr row) (sub : ∀ p ∈ row', p ∈ row) :
    RowFits dim X ws D addr row' := fun p hp => h p (sub p hp)

/-- The identity row denotes the identity on its row word. -/
theorem wdenotes_idRow (empty : ws.word e0 = []) :
    ∀ (row : List (ℕ × Bool)), RowFits dim X ws D addr row →
      WDenotes dim mat X ws (idRow e0 addr row) (rowWord ws addr row) (rowWord ws addr row)
        fun o i => if o = i then 1 else 0
  | [], _ => (wdenotes_identity (e0,false)).cast (by simp [portWordAt, empty]) (by simp [portWordAt, empty])
  | p :: row, fit => by
    have t := wdenotes_tensor (wdenotes_identity (dim := dim) (mat := mat) (X := X) (ws := ws) (portAt addr p))
      (wdenotes_idRow empty row (fit.sub fun q hq => List.mem_cons_of_mem p hq))
    refine (t.cast (rowWord_cons ws addr p row).symm (rowWord_cons ws addr p row).symm).congr_valid fit.word fit.word ?_
    intro o i ho hi
    rw [rowWord_cons] at ho hi
    obtain ⟨x,y,rfl,hx,hy⟩ := valid_append_iff.mp ho
    obtain ⟨x',y',rfl,hx',hy'⟩ := valid_append_iff.mp hi
    simp only [List.take_left' hx.length, List.drop_left' hx.length, List.take_left' hx'.length,
      List.drop_left' hx'.length]
    by_cases h1 : x = x'
    · subst h1
      by_cases h2 : y = y'
      · subst h2; simp
      · simp [h2]
    · have : ¬ x ++ y = x' ++ y' := fun e => h1 (List.append_inj e (by rw [hx.length, hx'.length])).1
      simp [h1, this]

/-- **A node represents a function of the assignments of the ribbons**: its expression denotes a
state `F` of its row word, and `F` at the colours of the row is `V` on assignments valid on the row. -/
def NodeRep (row : List (ℕ × Bool)) (c : CExpr S) (V : (ℕ → List ℕ) → K) : Prop :=
  ∃ F : List ℕ → K, WDenotes dim mat X ws c [] (rowWord ws addr row) (fun o _ => F o) ∧
    ∀ col, RowValid ws addr D row col → F (rowColour row col) = V col

/-- A node representation can be transported to an equal function. -/
theorem NodeRep.congr {row : List (ℕ × Bool)} {c : CExpr S} {V V' : (ℕ → List ℕ) → K}
    (h : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row c V)
    (same : ∀ col, RowValid ws addr D row col → V col = V' col) :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row c V' := by
  obtain ⟨F,hF,hV⟩ := h
  exact ⟨F,hF,fun col hc => (hV col hc).trans (same col hc)⟩

/-- **Rotation keeps the represented function.** -/
theorem nodeRep_rotNode (turns : GenuineTurns dim mat X D) (empty : ws.word e0 = [])
    {p : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr S} {V : (ℕ → List ℕ) → K}
    (fit : RowFits dim X ws D addr (p :: row))
    (h : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) (p :: row) c V) :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) (row ++ [p])
      (rotNode e0 addr p row c) V := by
  obtain ⟨F,hF,hV⟩ := h
  have fitRow : RowFits dim X ws D addr row := fit.sub fun q hq => List.mem_cons_of_mem p hq
  have rot := wdenotes_rotateExpr turns (portAt addr p) (fit p List.mem_cons_self).1 (fit p List.mem_cons_self).2
    fitRow.word (hF.cast rfl (rowWord_cons ws addr p row)) (wdenotes_idRow empty row fitRow)
  refine ⟨_,rot.cast rfl (by simp),fun col hcol => ?_⟩
  rw [rowValid_append] at hcol
  have hrow := length_rowColour hcol.1
  rw [rowColour_append, List.drop_left' hrow, List.take_left' hrow]
  have := hV col (by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hcol.2 q List.mem_cons_self
    · exact hcol.1 q hq)
  simpa [rowColour] using this

/-- **Side by side**, two nodes represent the product. -/
theorem nodeRep_tensor {row row' : List (ℕ × Bool)} {c c' : CExpr S} {V V' : (ℕ → List ℕ) → K}
    (h : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row c V)
    (h' : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row' c' V') :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) (row ++ row') (.tensor c c')
      fun col => V col * V' col := by
  obtain ⟨F,hF,hV⟩ := h
  obtain ⟨F',hF',hV'⟩ := h'
  have t := (wdenotes_tensor hF hF').cast rfl (rowWord_append ws addr row row').symm
  refine ⟨fun o => F (o.take (rowWord ws addr row).length) * F' (o.drop (rowWord ws addr row).length),
    t.congr (fun _ _ => by simp),fun col hcol => ?_⟩
  rw [rowValid_append] at hcol
  have hrow := length_rowColour hcol.1
  simp only [rowColour_append, List.take_left' hrow, List.drop_left' hrow]
  rw [hV col hcol.1, hV' col hcol.2]

/-- **A cap on the two first ports**, the two ends of the ribbon `e`, sums the ribbon. -/
theorem nodeRep_capNode (turns : GenuineTurns dim mat X D) (empty : ws.word e0 = [])
    {e : ℕ} {b : Bool} {row : List (ℕ × Bool)} {c : CExpr S} {V : (ℕ → List ℕ) → K}
    (fit : RowFits dim X ws D addr ((e,b) :: (e,!b) :: row)) (avoid : Avoids row e)
    (h : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) ((e,b) :: (e,!b) :: row) c V) :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row (capNode e0 addr (e,!b) row c)
      fun col => sumOver D (ribbonWord ws addr e) fun l => V (Function.update col e l) := by
  obtain ⟨F,hF,hV⟩ := h
  have fitRow : RowFits dim X ws D addr row := fit.sub fun q hq => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)
  set P := portWordAt ws (portAt addr (e,b)) with hP
  set P' := portWordAt ws (portAt addr (e,!b)) with hP'
  have hdual : P' = WordNode.dualWord P := portWordAt_flip ws (addr e) b
  have hdual' : WordNode.dualWord P' = P := by rw [hdual, dualWord_dualWord]
  have lenP : P'.length = P.length := by rw [hdual]; simp [WordNode.dualWord]
  have fitP : Fits dim X.letterOf D P := (fit _ List.mem_cons_self).1
  have fitP' : Fits dim X.letterOf D P' := (fit _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
  have capW := (wdenotes_cap turns (ws := ws) (portAt addr (e,!b)) fitP').cast (by rw [← hP', hdual']) rfl
  have layer := (wdenotes_tensor capW (wdenotes_idRow empty row fitRow)).cast rfl (List.nil_append _)
  have fitM : Fits dim X.letterOf D ((P ++ P') ++ rowWord ws addr row) := (fitP.append fitP').append fitRow.word
  have total := wdenotes_comp (hF.cast rfl (by simp [hP, hP'])) layer fitM
  refine ⟨fun o => sumOver D P fun x => F (x ++ (x.reverse ++ o)),
    total.congr_valid (fun a h => absurd h List.not_mem_nil) fitRow.word ?_,?_⟩
  · intro o i ho hi
    rw [valid_nil_iff] at hi
    subst hi
    rw [sumOver_append_word]
    refine (sumOver_congr D (P ++ P') (g := fun y => capRep P'.length [] y * F (y ++ o)) fun y hy => ?_).trans ?_
    · have ly := hy.length
      simp only [List.length_nil, List.take_zero, List.drop_zero, List.take_left' ly, List.drop_left' ly]
      refine (sumOver_congr D _ (g := fun z => (if o = z then 1 else 0) * (capRep P'.length [] y * F (y ++ z)))
        fun z _ => ?_).trans ?_
      · by_cases hz : o = z
        · subst hz; simp [P']
        · simp [hz]
      · rw [MagicBlocks.sumOver_delta D _ o ho]
    · rw [sumOver_append_word]
      refine sumOver_congr D P fun x hx => ?_
      have lx := hx.length
      have vrev : Valid D P' x.reverse := by rw [hdual]; exact valid_reverse hx
      refine (sumOver_congr D P' (g := fun x' => (if x.reverse = x' then 1 else 0) * F (x ++ (x.reverse ++ o)))
        fun x' hx' => ?_).trans ?_
      · have lx' := hx'.length
        unfold capRep
        rw [lenP, List.drop_left' lx, List.take_left' lx]
        by_cases e' : x' = x.reverse
        · subst e'; simp
        · simp [e', Ne.symm e']
      · rw [MagicBlocks.sumOver_delta D P' _ vrev]
  · intro col hcol
    have vrc := length_rowColour hcol
    have upd : ∀ l, Valid D (ribbonWord ws addr e) l →
        V (Function.update col e l) = F (portColour (Function.update col e l) (e,b) ++
          (portColour (Function.update col e l) (e,!b) ++ rowColour row col)) := by
      intro l hl
      rw [← hV _ ?_]
      · simp [rowColour_update avoid]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simpa using hl
        rcases List.mem_cons.mp hq with rfl | hq
        · simpa using hl
        rw [Function.update_of_ne (avoid q hq)]
        exact hcol q hq
    dsimp only
    rw [sumOver_congr D _ (fun l hl => upd l hl)]
    cases b
    · simp [portColour, P, portWordAt, portAt, ribbonWord]
    · simp only [portColour, Function.update_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, P, portWordAt,
        portAt, ribbonWord]
      rw [sumOver_dualWord]
      simp

end Nodes

end SymPlGH.Record.Direct
