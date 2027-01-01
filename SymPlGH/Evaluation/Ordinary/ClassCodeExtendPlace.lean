module

public import SymPlGH.Evaluation.Ordinary.ClassCodeRays
public import SymPlGH.Evaluation.Symmetric.Extension

/-!
# Every diagram of the code alphabet with extras is placed or zero

Lemmas 17.7 and 17.16 (the code `K_D` is the code of Theorem 17.5 run on the even palette `P_ev`, which contains
the host `C_X` with `T`, the gate `Ad_U` and the states `Q_g` of the odd fields; its coupons are diagrams of the
parity calculus of `{B; w}` up to known scalars) and Lemma 17.2. The code alphabet
extended by literal extras (`extendAlphabet (codeAlphabet D PK) E t`) has every diagram placed in an ordered tensor
library or zero as soon as `P_K` is placed and every extra is placed or zero (`placedOrZero_read_codeExtend`): the
generators of the code alphabet are placed (`codeGen_placed`), and a diagram whose generators are placed or zero is
placed or zero (`placed_read_of_gen`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Symmetric
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
  {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)

/-- **Every diagram of the code alphabet with extras is zero or placed** when `P_K` is placed and every extra is
zero or placed. -/
theorem placedOrZero_read_codeExtend (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    (hcopy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
      Lib.values 3)
    (hfour : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
      star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4)
    (hPK : Nonempty (PR (rectOf n (X := pair) (Y := pair) PK)))
    {E : Word Unit → Word Unit → Type} {t : ∀ {X Y : Word Unit}, E X Y → Mat (codeAlphabet D PK).dim X Y}
    (hE : ∀ {X Y : Word Unit} (e : E X Y), t e = 0 ∨ Nonempty (PR (rectOf n (t e))))
    {X Y : Word Unit} (d : Diagram (extendAlphabet (codeAlphabet D PK) E t).Gen X Y) :
    (extendAlphabet (codeAlphabet D PK) E t).read' d = 0 ∨
      Nonempty (PR (rectOf n ((extendAlphabet (codeAlphabet D PK) E t).read' d))) := by
  refine (placed_read_of_gen (Z := True) (G := (extendAlphabet (codeAlphabet D PK) E t).Gen)
    (rd := (extendAlphabet (codeAlphabet D PK) E t).read) hn hstar hunit hwire (fun g => ?_) d).symm.imp
    (fun h => h.1) id
  rcases g with g | e
  · exact Or.inl (codeGen_placed D PK hn hunit hcopy hfour hPK g)
  · exact (hE e).symm.imp id fun h => ⟨h, trivial⟩

end SymPlGH.Evaluation.Ordinary
