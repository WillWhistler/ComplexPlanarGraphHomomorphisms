module

public import SymPlGH.Problem.NativeSource.NativeSourceOneSegmentRoster
public import SymPlGH.Problem.NativeSource.NativeSourceOneEmptyPacket
public import SymPlGH.Problem.Native.NativeSuccessiveSourcePacket
public import SymPlGH.Problem.NativePacket.NativePacketMate
public import SymPlGH.Core.Native.NativeWordDag

/-!
# The original passages of a source-one word

A word address keeps the cut on the original ordered physical ports.
Concatenation and duality use the literal paid operations at that cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.NativeOwner

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed}

/-- An original word with both named source ends at the chosen base. -/
abbrev NativeSourceOneSegment (source : U → PlacedCheckerboardSource R false true lc rc embed) (one : U) :=
  {O : NativeOriginalSegment source // O.first = one ∧ O.last = one}

namespace NativeSourceOneSegment

variable {one : U}

variable (left : CheckerboardEncoderControl R false lc embed) (right : CheckerboardEncoderControl R true rc embed)

/-- The empty word uses the actual source-preserving occupied wire. -/
def empty (one : U) : NativeSourceOneSegment source one :=
  ⟨⟨one,one,0,Fin.elim0,0,Unit,NativeMarkedSourcePacket.empty left right⟩,rfl,rfl⟩

/-- A supplied source-one encoding gives the exact transported word. -/
def ofEncoding {O : NativeOriginalSegment source} (E : NativeSourceOneEncoding one O.packet) :
    NativeSourceOneSegment source one :=
  ⟨⟨one,one,E.arity,E.word,E.currents,E.Index,E.encoded⟩,rfl,rfl⟩

/-- Concatenate the two actual packets along their common named source. -/
def cat (A B : NativeSourceOneSegment source one) : NativeSourceOneSegment source one := by
  rcases A with ⟨⟨a,b,n,u,p,X,F⟩,ha,hb⟩
  rcases B with ⟨⟨c,d,m,v,q,Y,G⟩,hc,hd⟩
  change a = one at ha
  change b = one at hb
  change c = one at hc
  change d = one at hd
  subst a b c d
  exact ⟨⟨one,one,n+m,Fin.append u v,Fin.append p q,X × Y,F.successive left right G⟩,rfl,rfl⟩

/-- Turn the actual occupied cut around and use its two paid mates. -/
def dual (A : NativeSourceOneSegment source one) : NativeSourceOneSegment source one := by
  rcases A with ⟨⟨a,b,n,u,p,X,F⟩,ha,hb⟩
  change a = one at ha
  change b = one at hb
  subst a b
  exact ⟨⟨one,one,n,u ∘ Fin.rev,fun i => -p i.rev,X,F.dual⟩,rfl,rfl⟩

variable {A T : Type*}

/-- Interpret the printed instruction using its original signed letter
or its already defined typed child packets. -/
def readNode (letter : A → NativeSourceOneSegment source one) (previous : T → NativeSourceOneSegment source one) :
    WordNode A T → NativeSourceOneSegment source one
  | .empty => empty left right one
  | .letter a orientation => if orientation then (letter a).dual else letter a
  | .cat i j => cat left right (previous i) (previous j)
  | .dual i => (previous i).dual

/-- Interpret the packet DAG one typed record at each original address.
The program address can be reused without expanding its letter word. -/
def tape (letter : A → NativeSourceOneSegment source one) :
    {n : ℕ} → WordDag A n → Vector (NativeSourceOneSegment source one) n
  | _, .nil => #v[]
  | _, .push d node =>
    let earlier := tape letter d
    earlier.push (readNode left right letter earlier.get node)

/-- Pushing a node does not change the passage tape at the old addresses. -/
@[simp] theorem tape_get_castSucc {n : ℕ} (letter : A → NativeSourceOneSegment source one) (d : WordDag A n)
    (node : WordNode A (Fin n)) (i : Fin n) :
    (tape left right letter (d.push node)).get i.castSucc = (tape left right letter d).get i := by
  simp [tape]

/-- After pushing a node, the passage tape at the last address is the node read over the old tape. -/
@[simp] theorem tape_get_last {n : ℕ} (letter : A → NativeSourceOneSegment source one) (d : WordDag A n)
    (node : WordNode A (Fin n)) :
    (tape left right letter (d.push node)).get (Fin.last n) =
      readNode left right letter (tape left right letter d).get node := by
  simp [tape]

end NativeSourceOneSegment

end SymPlGH.TwoSorted
