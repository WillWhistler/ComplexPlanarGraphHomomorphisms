module

public import SymPlGH.Even.Direct.Compile.CompileCuts
public import SymPlGH.Even.Direct.ReadEnd

/-!
# The reads at the strand starts

Lemma 14.34 (one start variable per strand, read
by the reader at the start of the strand) and Lemma 14.23. The reader of a strand start is placed at
its letter on the port where its letter enters a node, the end `endOf` of its letter piece: the node
state is followed by a layer that is the identity on every port except this one, where the word is
the first piece, the letter read by the reader, and the last piece (`readPorts`, `readPiece`,
`readLayer`, `withReads`). At the dual end of a ribbon the pieces are the dual suffix, the dual
letter and the dual prefix. The readers are identities, so every node keeps the function it
represents (`nodeRep_withReads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- The ports of the three pieces of a strand start read at the end `c` of its ribbon: at the false end the prefix,
the letter and the suffix; at the true end, which reads the word of the ribbon in reversed dual order, the suffix, the
letter and the prefix, each in reversed dual order. -/
def readPorts (t : ℕ × ℕ × ℕ) (c : Bool) : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) :=
  if c then ((t.2.2, true), (t.2.1, true), (t.1, true)) else ((t.1, false), (t.2.1, false), (t.2.2, false))

/-- The reader of a strand start on the ports `u` of its pieces: the first piece, the reader on the letter, and the
last piece. -/
def readPiece (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) : CExpr S :=
  .tensor (.identity u.1) (.tensor (.comp (.identity u.2.1) (.read a)) (.identity u.2.2))

/-- The read layer of a row: the piece at the port `q0`, identities elsewhere. -/
def readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (piece : CExpr S) : List (ℕ × Bool) → CExpr S
  | [] => .identity (e0,false)
  | q :: row => .tensor (if q = q0 then piece else .identity (portAt addr q)) (readLayer e0 addr q0 piece row)

/-- The port of the reader of a strand start: its ribbon, at the end `endOf` of its letter piece. -/
def readPort (endOf : ℕ → Bool) (st : StrandStart × (ℕ × ℕ × ℕ)) : ℕ × Bool := (st.1.1, endOf st.2.2.1)

/-- The reader of a strand start at its port, on the letter of its letter piece read at that end. -/
def readPieceOf (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (st : StrandStart × (ℕ × ℕ × ℕ)) : CExpr S :=
  readPiece (letter (st.2.2.1, endOf st.2.2.1)) (readPorts st.2 (endOf st.2.2.1))

/-- **The reads of a node**: one read layer for every strand start whose ribbon the node reads at the end of its
letter (the start, the three addresses of its pieces). -/
def withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S) : CExpr S :=
  pieces.foldl (fun c st => if readPort endOf st ∈ row then
    .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) c

/-- **The cut of a word at a reader** (Lemma 14.34): the letter piece is one letter, the letter `a` of the reader,
between the first and the last piece of the word `W`. -/
def ReadCutAt (X : CompressedExpansion S) (ws : WordProgram) (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
    (W : Word) : Prop :=
  ∃ x, portWordAt ws u.2.1 = [x] ∧ a = X.letterOf x ∧ portWordAt ws u.1 ++ ([x] ++ portWordAt ws u.2.2) = W

/-- **The cut of a strand start at its read port**: its pieces cut the word of the port. -/
def ReadCut (X : CompressedExpansion S) (ws : WordProgram) (addr : ℕ → ℕ) (letter : ℕ × Bool → Fin n)
    (endOf : ℕ → Bool) (st : StrandStart × (ℕ × ℕ × ℕ)) : Prop :=
  ReadCutAt X ws (letter (st.2.2.1, endOf st.2.2.1)) (readPorts st.2 (endOf st.2.2.1))
    (portWordAt ws (portAt addr (readPort endOf st)))

/-- **A cut of the word of a ribbon cuts the word of its port at either end**, the reader reading the first letter of
the letter piece at that end. -/
theorem readCutAt_of_cut (X : CompressedExpansion S) (ws : WordProgram) (t : ℕ × ℕ × ℕ) (A : ℕ) (x : Letter)
    (hx : ws.word t.2.1 = [x]) (hW : ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word A) (c : Bool) :
    ReadCutAt X ws (X.letterOf ((portWordAt ws (t.2.1, c)).headD (0,false))) (readPorts t c)
      (portWordAt ws (A, c)) := by
  cases c
  · refine ⟨x, by simp [readPorts, portWordAt, hx], by simp [portWordAt, hx], ?_⟩
    simpa [readPorts, portWordAt] using hW
  · refine ⟨dualLetter x, by simp [readPorts, portWordAt, hx, WordNode.dualWord, dualLetter],
      by simp [portWordAt, hx, WordNode.dualWord, dualLetter], ?_⟩
    simp only [readPorts, portWordAt, ↓reduceIte]
    rw [← hW, WordNode.dualWord_append, WordNode.dualWord_append]
    simp [WordNode.dualWord, dualLetter]

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {ws : WordProgram} {D : ℕ → ℕ}

/-- **The reader of a strand start is the identity** on the word of its port. -/
theorem wdenotes_readPiece {W : Word} {a : Fin n} (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
    (hcut : ReadCutAt X ws a u W) (fit : Fits dim X.letterOf D W) :
    WDenotes dim mat X ws (readPiece a u) W W fun o i => if o = i then 1 else 0 := by
  obtain ⟨x, hx, rfl, hW⟩ := hcut
  have fx : Fits dim X.letterOf D [x] := fun a ha => fit a (by rw [← hW]; simp at ha; simp [ha])
  have f1 : Fits dim X.letterOf D (portWordAt ws u.1) := fun a ha => fit a (by rw [← hW]; simp [ha])
  have f3 : Fits dim X.letterOf D (portWordAt ws u.2.2) := fun a ha => fit a (by rw [← hW]; simp [ha])
  have r : WDenotes dim mat X ws (.comp (.identity u.2.1) (.read (X.letterOf x))) [x] [x]
      fun o i => if o = i then 1 else 0 := by
    have i1 := (wdenotes_identity (dim := dim) (mat := mat) (X := X) (ws := ws) u.2.1).cast hx hx
    have r1 : WDenotes dim mat X ws (.read (X.letterOf x)) [x] [x] fun o i => if o = i then 1 else 0 :=
      denotes_read (X.letterOf x)
    refine (wdenotes_comp i1 r1 fx).congr_valid fx fx fun o i ho _ => ?_
    exact MagicBlocks.sumOver_delta D [x] o ho (fun m => if m = i then 1 else 0)
  have i1 := wdenotes_identity (dim := dim) (mat := mat) (X := X) (ws := ws) u.1
  have i3 := wdenotes_identity (dim := dim) (mat := mat) (X := X) (ws := ws) u.2.2
  have whole := wdenotes_tensor_id i1 (wdenotes_tensor_id r i3 fx f3) f1 (fx.append f3)
  exact whole.cast hW hW

variable {addr : ℕ → ℕ} {e0 : ℕ}

/-- **A read layer is the identity** on the word of its row. -/
theorem wdenotes_readLayer (empty : ws.word e0 = []) (q0 : ℕ × Bool) {piece : CExpr S}
    (hpiece : WDenotes dim mat X ws piece (portWordAt ws (portAt addr q0)) (portWordAt ws (portAt addr q0))
      fun o i => if o = i then 1 else 0) :
    ∀ row : List (ℕ × Bool), RowFits dim X ws D addr row →
      WDenotes dim mat X ws (readLayer e0 addr q0 piece row) (rowWord ws addr row) (rowWord ws addr row)
        fun o i => if o = i then 1 else 0
  | [], _ => (wdenotes_identity (e0,false)).cast (by simp [portWordAt, empty]) (by simp [portWordAt, empty])
  | q :: row, fit => by
    have ih := wdenotes_readLayer empty q0 hpiece row (fit.sub fun q' hq' => List.mem_cons_of_mem q hq')
    have hq : WDenotes dim mat X ws (if q = q0 then piece else .identity (portAt addr q))
        (portWordAt ws (portAt addr q)) (portWordAt ws (portAt addr q)) fun o i => if o = i then 1 else 0 := by
      by_cases h : q = q0
      · subst h
        simp only [↓reduceIte]
        exact hpiece
      · simp only [h, ↓reduceIte]
        exact wdenotes_identity _
    exact (wdenotes_tensor_id hq ih (fit q List.mem_cons_self).1
      (fit.sub fun q' hq' => List.mem_cons_of_mem q hq').word).cast rfl rfl

/-- **Following a node by an identity layer keeps the function it represents.** -/
theorem nodeRep_comp_id {row : List (ℕ × Bool)} {c layer : CExpr S} {V : (ℕ → List ℕ) → K}
    (h : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row c V)
    (hl : WDenotes dim mat X ws layer (rowWord ws addr row) (rowWord ws addr row) fun o i => if o = i then 1 else 0)
    (fit : Fits dim X.letterOf D (rowWord ws addr row)) :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row (.comp c layer) V := by
  obtain ⟨F,hF,hV⟩ := h
  refine ⟨F,(wdenotes_comp hF hl fit).congr_valid (fun a h => absurd h List.not_mem_nil) fit fun o i ho _ => ?_,hV⟩
  exact MagicBlocks.sumOver_delta D _ o ho F

/-- **The reads keep the function a node represents** (Lemma 14.34): every read is the identity. -/
theorem nodeRep_withReads (empty : ws.word e0 = []) (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool)
    {row : List (ℕ × Bool)} (fit : RowFits dim X ws D addr row) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) {c : CExpr S} {V : (ℕ → List ℕ) → K},
      (∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st) →
      NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row c V →
      NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row
        (withReads letter endOf e0 addr row pieces c) V
  | [], _, _, _, h => h
  | st :: rest, c, V, hp, h => by
    unfold withReads
    rw [List.foldl_cons]
    refine nodeRep_withReads empty letter endOf fit rest (fun st' hst' => hp st' (List.mem_cons_of_mem _ hst')) ?_
    by_cases hin : readPort endOf st ∈ row
    · simp only [hin, ↓reduceIte]
      have fitW : Fits dim X.letterOf D (portWordAt ws (portAt addr (readPort endOf st))) := (fit _ hin).1
      have piece := wdenotes_readPiece (dim := dim) (mat := mat) (X := X) (D := D) _
        (hp st List.mem_cons_self hin) fitW
      exact nodeRep_comp_id h (wdenotes_readLayer empty _ piece row fit) fit.word
    · simp only [hin, ↓reduceIte]
      exact h

end SymPlGH.Record.Direct
