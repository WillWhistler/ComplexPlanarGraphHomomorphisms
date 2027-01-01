module

public import SymPlGH.Paper.Section14PlusFoldEnvSgC

/-!
# A layout of the fold with more label keys (proof of Lemma 14.36)

The keys with names of the discs of Rule 1 are placed after the catalogue of the label keys. The layout with the label
keys `0, …, n x - 1` read at themselves and the other data of a layout `Ly` (`PlusFoldLayout.extendLab`) carries the
data of the strings of `Ly` (`PlusClsData.ofPrefix`), for maps of the first part that agree with those of `Ly` at its
label keys: the data read the maps of the first part only at the places of the names and of the slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB)

/-- **The layout with the label keys `0, …, n x - 1`** read at themselves, and the other data of `Ly`. -/
def PlusFoldLayout.extendLab {Context : Type} (Ly : PlusFoldLayout Context) (n : Context → ℕ) :
    PlusFoldLayout Context where
  LabKey := ℕ
  ClsKey := Ly.ClsKey
  DiscKey := Ly.DiscKey
  labKeys x := List.range (n x)
  clsKeys := Ly.clsKeys
  discKeys := Ly.discKeys
  labCode k := k
  nDir := Ly.nDir
  rootPos := Ly.rootPos

variable {d r : ℕ} {Ω K : Type} [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]
  {G Nm Off : Type} [Group G] [Fintype G] [MulAction G Nm] [Fintype Nm] [Fintype Off] [Nonempty Off]
  {Context : Type} {bits : BitEncoding Context} {Ly : PlusFoldLayout Context} {arity : Context → ℕ}
  {φ : Fin d → Fin d → Fin d → Fin d}
  {dom : (x : Context) → (Fin (arity x) → Fin d) → Prop}
  {labMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r}
  {cls : Ω → K} {station : Off → Ω → Prop} {rep : Off → K → Ω} {codeN : Nm → Fin r} {codeG : G → Fin r}
  {nodesP : Program Context (List NodeC) bits (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)))}
  {posNameP : Program (Context × ℕ) ℕ (prodBitEncoding bits NB) NB}
  {posBP : Program (Context × ((ℕ × ℕ) × ℕ)) ℕ (prodBitEncoding bits (prodBitEncoding (prodBitEncoding NB NB) NB)) NB}
  {offRP offDP : Program ((Context × ℕ) × Off) Off (prodBitEncoding (prodBitEncoding bits NB) (finTypeBits Off))
    (finTypeBits Off)}
  {leafP : Program ((Context × ℕ) × (G × Off × Ω × K)) (List Nm)
    (prodBitEncoding (prodBitEncoding bits NB) (finTypeBits (G × Off × Ω × K))) (listBitEncoding (finTypeBits Nm))}

/-- **The data of the strings at the layout with more label keys**: when the label keys of `Ly` are read at their
places, the new layout has at least as many label keys, and the new maps of the first part agree with the maps of `Ly`
at its label keys. -/
def PlusClsData.ofPrefix {x : Context}
    (Dt : PlusClsData bits Ly φ dom labMap cls station rep codeN codeG nodesP posNameP posBP offRP offDP leafP x)
    (n : Context → ℕ) (labMap' : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r)
    (hcode : ∀ i (hi : i < (Ly.labKeys x).length), Ly.labCode (Ly.labKeys x)[i] = i)
    (hn : (Ly.labKeys x).length ≤ n x)
    (hagree : ∀ ℓ < (Ly.labKeys x).length, ∀ z, dom x z → labMap' x ℓ z = labMap x ℓ z) :
    PlusClsData bits (Ly.extendLab n) φ dom labMap' cls station rep codeN codeG nodesP posNameP posBP offRP offDP
      leafP x where
  Dg := Dt.Dg
  F := Dt.F
  hcls := Dt.hcls
  hst := Dt.hst
  hrep := Dt.hrep
  hleaf := Dt.hleaf
  hnodes := Dt.hnodes
  posName := Dt.posName
  posB := Dt.posB
  hname := Dt.hname
  hb := Dt.hb
  hR := Dt.hR
  hD := Dt.hD
  M := Dt.M
  kc := Dt.kc
  hkeys := Dt.hkeys
  hposName Y hY hl := lt_of_lt_of_le (Dt.hposName Y hY hl) (by simpa [PlusFoldLayout.extendLab] using hn)
  hnu Y hY hl z hz _ := by
    have h1 := Dt.hposName Y hY hl
    have hb : Dt.posName Y < ((Ly.extendLab n).labKeys x).length := by
      simpa [PlusFoldLayout.extendLab] using lt_of_lt_of_le h1 hn
    have e : (Ly.extendLab n).labCode (((Ly.extendLab n).labKeys x)[Dt.posName Y]'hb) = Dt.posName Y := by
      simp [PlusFoldLayout.extendLab]
    rw [e, hagree _ h1 z hz, ← hcode _ h1]
    exact Dt.hnu Y hY hl z hz h1
  hposB Y hY c ch h := lt_of_lt_of_le (Dt.hposB Y hY c ch h) (by simpa [PlusFoldLayout.extendLab] using hn)
  hbv Y hY c ch h z hz _ := by
    have h1 := Dt.hposB Y hY c ch h
    have hb : Dt.posB Y c ch < ((Ly.extendLab n).labKeys x).length := by
      simpa [PlusFoldLayout.extendLab] using lt_of_lt_of_le h1 hn
    have e : (Ly.extendLab n).labCode (((Ly.extendLab n).labKeys x)[Dt.posB Y c ch]'hb) = Dt.posB Y c ch := by
      simp [PlusFoldLayout.extendLab]
    rw [e, hagree _ h1 z hz, ← hcode _ h1]
    exact Dt.hbv Y hY c ch h z hz h1
  hpres := Dt.hpres

end SymPlGH.Paper.Section14Record
