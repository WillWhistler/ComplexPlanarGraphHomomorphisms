module

public import SymPlGH.Decision.Compile.Bal.Shape
public import SymPlGH.Decision.Spaces.LeafExpr

/-!
# The coherence diagrams onto right-nested words

Theorem 43.4 and Section 43 (the coherence maps are generated). Every word is joined to the
right-nested word on its letters by a diagram of coherence maps (`canonD`), built from the diagrams that join
two right-nested words to the right-nested word on the concatenated letters (`appendD`). Its matrix is
generated, so the value of a leaf expression carried to the right-nested word on its letters is generated
(`LeafExpr.nestedEval_mem`); on a word in one letter that right-nested word is the right-nested power of the
letter (`canonL_wlistL_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Spaces Word

section Diagrams

variable {L : Type} {G : Word L → Word L → Type}

/-- **The coherence diagram from two right-nested words to the right-nested word on their letters.** -/
def appendD : (l₁ l₂ : List L) → Diagram G (.tensor (canonL l₁) (canonL l₂)) (canonL (l₁ ++ l₂))
  | [], _ => .unitL _
  | [_], [] => .unitR _
  | [_], _ :: _ => .id _
  | a :: b :: l₁, l₂ => .comp (.assoc _ _ _) (.tensor (.id (.letter a)) (appendD (b :: l₁) l₂))

/-- **The coherence diagram from a word to the right-nested word on its letters.** -/
def canonD : (W : Word L) → Diagram G W (canonL (wlistL W))
  | .empty => .id _
  | .letter _ => .id _
  | .tensor U V => .comp (.tensor (canonD U) (canonD V)) (appendD (wlistL U) (wlistL V))

end Diagrams

/-- The letters of a word in one letter are a repetition of it. -/
theorem wlistL_unit (W : Word Unit) : wlistL W = List.replicate (wlistL W).length () :=
  List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩

/-- **The right-nested word on the letters of a word in one letter** is the right-nested power. -/
theorem canonL_wlistL_unit (W : Word Unit) :
    canonL (wlistL W) = canonL (List.replicate (wlistL W).length ()) := by
  rw [← wlistL_unit]

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Decision.Spaces.LeafExpr

open SymPlGH.Decision.Compile.Bal Word

variable {pw : ℕ → Word Unit} {F : Alphabet Unit} {pv : ∀ k, Word.Mat F.dim .empty (pw k)}
  {cup : Word.Mat F.dim .empty (.tensor (.letter ()) (.letter ()))}

variable (pw pv cup) in
/-- The value of a leaf expression carried to the right-nested word on its letters. -/
def nestedEval (e : LeafExpr) : Word.Mat F.dim .empty (canonL (wlistL (e.word pw))) :=
  F.read' (canonD (e.word pw)) * e.eval pw pv cup

/-- **The value of a leaf expression on the right-nested word of its letters is generated** when the
palette states and the cup are. -/
theorem nestedEval_mem (hpal : ∀ k, pv k ∈ F.homSpan .empty (pw k))
    (hcup : cup ∈ F.homSpan .empty (.tensor (.letter ()) (.letter ()))) (e : LeafExpr) :
    e.nestedEval pw pv cup ∈ F.homSpan .empty (canonL (wlistL (e.word pw))) :=
  F.comp_mem (eval_mem hpal hcup e) (F.read_mem _)

end SymPlGH.Decision.Spaces.LeafExpr
