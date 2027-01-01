module

public import SymPlGH.Problem.NativeSource.NativeSourceOnePassageTape
public import SymPlGH.Problem.White.WhiteBigonNativePaymentProgram

/-!
# Read the native passage units along the signed word DAG

Each word contributes three field units. The empty word supplies the
original shore wires, concatenation pays for each supported spectator,
and duality preserves the units of the literal mates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.NativeOwner

/-- Projector and two forward shore payments for one word. -/
abbrev NativePassageFactors (E : Type*) := E × (E × E)

namespace NativePassageFactors

variable {E : Type*} [Monoid E]

/-- The literal tensor cut and the two successive marked passages. -/
def cat (left right : E) (F G : NativePassageFactors E) : NativePassageFactors E :=
  (F.1 * G.1,
    ((left * (F.1 * G.1)) * ((F.1 * G.2.1) * (F.2.1 * G.1)),
     (right * (F.1 * G.1)) * ((F.1 * G.2.2) * (F.2.2 * G.1))))

/-- Interpret the packed projector and shore units in the fixed field. -/
def map {D : Type*} [Monoid D] (evaluate : E →* D) (row : NativePassageFactors E) : NativePassageFactors D :=
  (evaluate row.1,(evaluate row.2.1,evaluate row.2.2))

/-- Evaluating a concatenation concatenates the evaluations. -/
@[simp] theorem map_cat {D : Type*} [Monoid D] (evaluate : E →* D) (left right : E) (F G : NativePassageFactors E) :
    map evaluate (cat left right F G) = cat (evaluate left) (evaluate right) (map evaluate F) (map evaluate G) := by
  simp only [cat,map,map_mul]

end NativePassageFactors

namespace NativeSourceOneSegment

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (left : CheckerboardEncoderControl R false lc embed) (right : CheckerboardEncoderControl R true rc embed)

/-- The three units of the stored literal physical word. -/
def fieldFactors (A : NativeSourceOneSegment source one) : NativePassageFactors P.field.Kˣ :=
  (A.val.packet.cut.projectorScale,(A.val.packet.left.scale,A.val.packet.right.scale))

/-- The empty passage segment has field factors 1 and the two wire scales. -/
@[simp] theorem fieldFactors_empty :
    (empty (source := source) left right one).fieldFactors = (1,(left.wireScale,right.wireScale)) := rfl

/-- Taking the dual keeps the field factors. -/
@[simp] theorem fieldFactors_dual (A : NativeSourceOneSegment source one) : A.dual.fieldFactors = A.fieldFactors := by
  rcases A with ⟨⟨a,b,n,u,p,X,F⟩,ha,hb⟩
  change a = one at ha
  change b = one at hb
  subst a b
  rfl

/-- The field factors of a concatenation combine the field factors with the wire scales. -/
@[simp] theorem fieldFactors_cat (F G : NativeSourceOneSegment source one) :
    (cat left right F G).fieldFactors = NativePassageFactors.cat left.wireScale right.wireScale
      F.fieldFactors G.fieldFactors := by
  rcases F with ⟨⟨a,b,n,u,p,X,F⟩,ha,hb⟩
  rcases G with ⟨⟨c,d,m,v,q,Y,G⟩,hc,hd⟩
  change a = one at ha
  change b = one at hb
  change c = one at hc
  change d = one at hd
  subst a b c d
  rfl

end NativeSourceOneSegment

namespace NativePassageFactors

variable {E A T : Type*} [Monoid E]

/-- Follow the factor row of one instruction. The stored mates share
their forward packet's factor. -/
def readNode (left right : E) (letter : A → NativePassageFactors E) (previous : T → NativePassageFactors E) :
    WordNode A T → NativePassageFactors E
  | .empty => (1,(left,right))
  | .letter a _ => letter a
  | .cat i j => cat left right (previous i) (previous j)
  | .dual i => previous i

/-- Reading a word node commutes with applying a monoid homomorphism to all passage factors. -/
@[simp] theorem map_readNode {D : Type*} [Monoid D] (evaluate : E →* D) (left right : E)
    (letter : A → NativePassageFactors E) (previous : T → NativePassageFactors E) (node : WordNode A T) :
    map evaluate (readNode left right letter previous node) =
      readNode (evaluate left) (evaluate right) (map evaluate ∘ letter) (map evaluate ∘ previous) node := by
  cases node with
  | empty => simp [readNode,map]
  | letter => rfl
  | cat i j => exact map_cat evaluate left right (previous i) (previous j)
  | dual => rfl

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (left : CheckerboardEncoderControl R false lc embed) (right : CheckerboardEncoderControl R true rc embed)

end NativePassageFactors

end SymPlGH.TwoSorted
