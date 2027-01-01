module

public import SymPlGH.Even.Direct.White.WhitePetalFuseWithin
public import SymPlGH.Even.Direct.Degree.DegreeTwoWrite
public import SymPlGH.Even.Direct.CrossStep
public import SymPlGH.Even.Direct.WellFormedStep
public import SymPlGH.Even.Direct.PassWell

/-!
# The fusion writer

Section 14: **the body fusion of a plane disk of old nodes**. The
words the fusion reads are written after the program (`ReplayTable.FoldedExtraction.fuseMoreOf`), the nodes of the
disk start in the normal form, the greedy elimination removes every internal ribbon and the remaining nodes are
juxtaposed into one node, rotated to start at the first boundary port (`ReplayTable.FoldedExtraction.fusedNode`); the
disk is replaced by the owner of that node, in the owner normal form, on the boundary ports
(`ReplayTable.FoldedExtraction.fuseWrite`). The value is the scale of the
fused node times the value of the written drawing, the drawing stays well formed, and the owner is in the normal form
(`ReplayTable.FoldedExtraction.fuseWrite_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **A node the fusion takes stays one after words are appended**, its recipe reading old addresses. -/
theorem FuseNode.append {ws : WordProgram} {word : ℕ → Word} {v : MacroVertex} (h : X.FuseNode ws word v)
    (inside : ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) (more : WordProgram) :
    X.FuseNode (ws ++ more) word v := by
  rcases h with h | h | ⟨vb,va,J₀,hr,hb,ha,tb,ta,cb,ca,hsrc,htgt,tJ,nat⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right
    have hin := inside _ hr
    obtain ⟨⟨ib,ia⟩,iJ⟩ := hin
    have wb := Expr.words_append ws more vb ib
    have wa := Expr.words_append ws more va ia
    have wJ := Expr.words_append ws more J₀ iJ
    have open' : ∀ s (e : Expr), e.Within ws.length → T.OpenFactor ws s e → T.OpenFactor (ws ++ more) s e := by
      intro s e ie he
      rcases he with (⟨w,rfl,hw⟩ | ⟨l,hl,x,y,rfl⟩) | ⟨w,rfl⟩
      · exact Or.inl (Or.inl ⟨w,rfl,by rw [WordProgram.word_append _ _ ie]; exact hw⟩)
      · exact Or.inl (Or.inr ⟨l,hl,x,y,rfl⟩)
      · exact Or.inr ⟨w,rfl⟩
    refine ⟨vb,va,J₀,hr,open' _ _ ib hb,open' _ _ ia ha,fun l x y e => ?_,fun l x y e => ?_,fun w e => ?_,
      fun w e => ?_,?_,?_,typed_append ws more J₀ iJ tJ,fun s => ?_⟩
    · subst e
      rw [WordProgram.word_append _ _ ib.1,WordProgram.word_append _ _ ib.2]
      exact tb l x y rfl
    · subst e
      rw [WordProgram.word_append _ _ ia.1,WordProgram.word_append _ _ ia.2]
      exact ta l x y rfl
    · subst e
      rw [WordProgram.word_append _ _ ib]
      exact cb w rfl
    · subst e
      rw [WordProgram.word_append _ _ ia]
      exact ca w rfl
    · rw [wJ.1,wb.2,wa.2]; exact hsrc
    · rw [wJ.2]; exact htgt
    · rw [wJ.1,wJ.2,Expr.eval_append _ _ _ _ iJ]; exact nat s

variable (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))

/-- The word addresses of the ribbons of the disk: the internal ribbons and the ribbons of the boundary ports. -/
def fuseRibs : List ℕ := (IO ++ Bd.map Prod.fst).map m.address

/-- The rows of the nodes of the disk, read at the word addresses of their ribbons. -/
def fuseRows : List (List (ℕ × Bool)) := O.map fun v => v.2.map fun q => (m.address q.1,q.2)

/-- **The words written by the fusion of the disk.** -/
def fuseMoreOf : WordProgram := X.fuseMore m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O)

/-- The addresses of the fusion of the disk. -/
def fuseF : FuseAddrs := X.fuseAddrsOf m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O)

/-- The address of the word of a port of the disk. -/
def fusePA (q : ℕ × Bool) : ℕ := X.fuseCrossAddr m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O) (m.address q.1,q.2)

/-- The address of the row word of the node numbered `i`. -/
def fuseRowAddr (i : ℕ) : ℕ := X.fuseKeyAddr m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O) (.row i)

/-- The nodes of the disk at the start of the fusion. -/
def fuseStart : List (List (ℕ × Bool) × NFPay K) :=
  O.mapIdx fun i v => (v.2,initPay T (X.fuseF m O IO Bd) (X.fusePA m O IO Bd) (X.fuseRowAddr m O IO Bd) i v)

/-- The juxtaposition of the nodes left by the elimination. -/
def fusedClosed : List (ℕ × Bool) × NFPay K :=
  X.closeNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd)
    (X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) IO.length
      (X.fuseStart m O IO Bd))

/-- **The fused node of the disk** (for Lemma 14.13): the juxtaposition of the nodes left by the
elimination, rotated to start
at the first boundary port. -/
def fusedNode : List (ℕ × Bool) × NFPay K :=
  X.rotKNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd)
    ((X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0,false))) (X.fusedClosed m O IO Bd)

/-- **The owner of the fused disk** (for Lemma 14.13): the map of the fused node fed by the vacuum
coupons of its factors. -/
def fusedOwner : MacroVertex :=
  (.inr (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2),(X.fusedNode m O IO Bd).1)

/-- **The fusion writer** (for Lemma 14.13): the words of the fusion written after the program, and the disk `O` over
its internal ribbons `IO` replaced by the owner of the fused node. -/
def fuseWrite : Macro :=
  (m.extendWords (X.fuseMoreOf m O IO Bd)).replaceRegion O [X.fusedOwner m O IO Bd] IO []

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
