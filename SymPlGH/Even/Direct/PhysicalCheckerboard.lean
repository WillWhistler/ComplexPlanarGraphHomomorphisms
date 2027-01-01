module

public import SymPlGH.Even.Direct.PhysicalTable
public import SymPlGH.Even.Direct.White.WhiteBigonCheckerboard

/-!
# The coupon table of the replay: the physical coupons of the checkerboard

See Theorem 14.1 and Lemma 14.4. The coupon table
`A` of the direct replay is fixed with the datum (Section 14). Its
physical part is written here: the letters of the two strands and of the host index have
dimension `q`, COPY is the coordinate copy, and the corners are
`checkerboardRowProjection` (`P_x = e_x e_xᵀ`) and `checkerboardColumnProjection`
(`Q_y = q⁻¹ H_{·y} H_{·y}^*`), read on natural indices with zero outside `q`. Every other
label is read from the old table `old` (the coupons of the old part: completed coupons,
decoders, vacua, the tables `C_Σ`, passages and junctions, Lemma 14.23).

`PhysicalTable.ofHadamard`: this table satisfies `PhysicalTable … q⁻¹`, so the flat
white-bigon identity holds with `T = q⁻¹ = |U_{xy}|²` (Theorem 14.10).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {q : ℕ}

/-- The entry of the corner `P` at the colour `i` and host indices `(a, b)`. -/
def cornerPEntry : List ℕ → K
  | [i,a,b] => (if a = i then 1 else 0) * (if b = i then 1 else 0)
  | _ => 0

/-- The entry of the corner `Q` at the colour `j` and host indices `(a, b)`. -/
def cornerQEntry (H : Matrix (Fin q) (Fin q) K) : List ℕ → K
  | [j,a,b] => ((q : K)⁻¹ * natEntry H a j) * star (natEntry H b j)
  | _ => 0

/-- The coupon table with its physical part (Theorem 14.1) and the old table `old` on
every other label. -/
def physicalAlphabet (L : PhysicalLabels) (H : Matrix (Fin q) (Fin q) K) (old : Alphabet K) : Alphabet K where
  dim n := if n = L.strandL ∨ n = L.strandR ∨ n = L.host then q else old.dim n
  coupon label U V o i :=
    if label = L.copy then (if AllEqual o then 1 else 0)
    else if label = L.cornerP then cornerPEntry o
    else if label = L.cornerQ then cornerQEntry H o
    else old.coupon label U V o i

/-- The three physical coupon labels are distinct. -/
structure PhysicalLabels.Distinct (L : PhysicalLabels) : Prop where
  copyP : L.copy ≠ L.cornerP
  copyQ : L.copy ≠ L.cornerQ
  PQ : L.cornerP ≠ L.cornerQ

/-- **The checkerboard corners satisfy the physical table** with `T = q⁻¹` (Lemma 14.4,
`checkerboardTwoCornersTrace`). -/
def PhysicalTable.ofHadamard (L : PhysicalLabels) (distinct : L.Distinct) (H : Matrix (Fin q) (Fin q) K)
    (hadamard : H.IsHadamard) (old : Alphabet K) :
    PhysicalTable (physicalAlphabet L H old) L (q : K)⁻¹ where
  v i a := if a = i then 1 else 0
  w i b := if b = i then 1 else 0
  s j a := (q : K)⁻¹ * natEntry H a j
  t j b := star (natEntry H b j)
  copy W l := by simp only [physicalAlphabet,↓reduceIte]
  cornerP W i a b := by
    simp only [physicalAlphabet,distinct.copyP.symm,↓reduceIte,cornerPEntry]
  cornerQ W j a b := by
    simp only [physicalAlphabet,distinct.copyQ.symm,distinct.PQ.symm,↓reduceIte,cornerQEntry]
  trace i j hi hj := by
    have dimL : (physicalAlphabet L H old).dim L.strandL = q := by simp [physicalAlphabet]
    have dimR : (physicalAlphabet L H old).dim L.strandR = q := by simp [physicalAlphabet]
    have dimH : (physicalAlphabet L H old).dim L.host = q := by simp [physicalAlphabet]
    have iq : i < q := dimL ▸ hi
    have jq : j < q := dimR ▸ hj
    have inH : i < (physicalAlphabet L H old).dim L.host := by rw [dimH]; exact iq
    simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero]
    rw [sum_fin_delta_right inH (fun m => (q : K)⁻¹ * natEntry H m j),
      sum_fin_delta_right inH (fun m => star (natEntry H m j))]
    simp only [natEntry,iq,jq,and_self,dite_true]
    rw [mul_assoc,Unitary.mul_star_self_of_mem (hadamard.apply_mem ⟨i,iq⟩ ⟨j,jq⟩),mul_one]

end SymPlGH.Record.Direct
