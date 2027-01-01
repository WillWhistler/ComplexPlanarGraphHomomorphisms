module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPrefixes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainPrograms

/-!
# The raw key of a step

Lemma 17.26 (Use precisely those raw positions as the key `κ`, including old positions if consulted).

* **The labelled strand matrix of an atom of the compiled expression depends on the tags only through the
  configuration of its references** (`compiledMLP_congr`); so does its labelled list kernel (`compiledKerL`,
  `compiledKerL_congr`), and the labelled evaluation is the labelled list kernel of these kernels
  (`lvalB_compiledMLP_eq_lkval`).
* **The raw positions of a list of labelled atoms** (`rawKeyPos`), those inside a tuple (`rawKeyAt`), and the raw key
  of a tuple, the tuple read there (`rawKey`). Tuples with the same raw key have the same configurations of the
  references of these atoms (`refConfig_eq_of_rawKey`), so an expression over these atoms has the same labelled list
  kernel at both tuples (`lkval_compiledKerL_eq_of_rawKey`).
* Two tuples have the same raw key exactly when they agree at the raw positions (`rawKey_eq_iff`). **The raw key is a
  congruence of every coordinatewise operation** (`rawKey_labelCongruence`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section RawKeys

variable {n : ℕ} {S : CouponSignature n} {nC : ℕ}

/-- The raw positions the tag references of a labelled atom consult. -/
def refPos (a : RefAtomL S nC) : List ℕ := [a.2.1.1.2, a.2.1.2.1.2, a.2.1.2.2.2]

/-- **The raw positions of a list of labelled atoms.** -/
def rawKeyPos (as : List (RefAtomL S nC)) : List ℕ := as.flatMap refPos

/-- The raw positions of a list of labelled atoms inside tuples of length `m`. -/
def rawKeyAt (as : List (RefAtomL S nC)) (m : ℕ) : List (Fin m) :=
  (rawKeyPos as).filterMap fun p => if h : p < m then some ⟨p, h⟩ else none

/-- **The raw key of a tuple** at a list of labelled atoms: the tuple read at the raw positions inside it. -/
def rawKey {D : ℕ} (as : List (RefAtomL S nC)) {m : ℕ} (z : Fin m → Fin D) : Fin (rawKeyAt as m).length → Fin D :=
  fun i => z ((rawKeyAt as m).get i)

/-- The entry of `List.ofFn z` at a valid position. -/
theorem getD_ofFn_of_lt {m D : ℕ} (z : Fin m → Fin D) {p : ℕ} (h : p < m) (dflt : Fin D) :
    (List.ofFn z).getD p dflt = z ⟨p, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The entry of `List.ofFn z` past its end is the default. -/
theorem getD_ofFn_of_le {m D : ℕ} (z : Fin m → Fin D) {p : ℕ} (h : m ≤ p) (dflt : Fin D) :
    (List.ofFn z).getD p dflt = dflt := by
  simp [List.getD_eq_getElem?_getD, show ¬ p < m by omega]

/-- Tuples with the same raw key agree at every raw position. -/
theorem getD_eq_of_rawKey {D : ℕ} (as : List (RefAtomL S nC)) {m : ℕ} {z z' : Fin m → Fin D}
    (h : rawKey as z = rawKey as z') {p : ℕ} (hp : p ∈ rawKeyPos as) (dflt : Fin D) :
    (List.ofFn z).getD p dflt = (List.ofFn z').getD p dflt := by
  by_cases hm : p < m
  · have hmem : (⟨p, hm⟩ : Fin m) ∈ rawKeyAt as m :=
      List.mem_filterMap.mpr ⟨p, hp, by simp only [hm, ↓reduceDIte]⟩
    obtain ⟨i, hi⟩ := List.get_of_mem hmem
    have e := congrFun h i
    simp only [rawKey, hi] at e
    rw [getD_ofFn_of_lt z hm, getD_ofFn_of_lt z' hm, e]
  · rw [getD_ofFn_of_le z (by omega), getD_ofFn_of_le z' (by omega)]

/-- **Two tuples have the same raw key exactly when they agree at the raw positions.** -/
theorem rawKey_eq_iff {D : ℕ} [NeZero D] (as : List (RefAtomL S nC)) {m : ℕ} (z z' : Fin m → Fin D) :
    rawKey as z = rawKey as z' ↔ ∀ p ∈ rawKeyPos as, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0 := by
  refine ⟨fun h p hp => getD_eq_of_rawKey as h hp 0, fun h => funext fun i => ?_⟩
  obtain ⟨q, hq, hqi⟩ := List.mem_filterMap.mp (List.get_mem (rawKeyAt as m) i)
  by_cases hqm : q < m
  · simp only [hqm, ↓reduceDIte, Option.some.injEq] at hqi
    have e := h q hq
    rw [getD_ofFn_of_lt z hqm, getD_ofFn_of_lt z' hqm] at e
    show z ((rawKeyAt as m).get i) = z' ((rawKeyAt as m).get i)
    rw [← hqi]
    exact e
  · simp only [hqm, ↓reduceDIte, reduceCtorEq] at hqi

/-- **Tuples with the same raw key have the same configurations of the references of the atoms.** -/
theorem refConfig_eq_of_rawKey {D : ℕ} [NeZero D] (as : List (RefAtomL S nC)) {m : ℕ} {z z' : Fin m → Fin D}
    (h : rawKey as z = rawKey as z') {a : RefAtomL S nC} (ha : a ∈ as) :
    refConfig (List.ofFn z, List.ofFn z) a.2.1 = refConfig (List.ofFn z', List.ofFn z') a.2.1 := by
  have hp : ∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0 := fun p hp' =>
    getD_eq_of_rawKey as h (List.mem_flatMap.mpr ⟨a, ha, hp'⟩) 0
  have e1 := hp a.2.1.1.2 (by simp [refPos])
  have e2 := hp a.2.1.2.1.2 (by simp [refPos])
  have e3 := hp a.2.1.2.2.2 (by simp [refPos])
  simp only [refConfig, refTag, ite_self, e1, e2, e3]

end RawKeys

namespace Ribbon

section Kernels

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The labelled strand matrix of an atom depends on the tags only through the configuration of its
references.** -/
theorem compiledMLP_congr {kt : ℕ} (t t' : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    (h : refConfig (List.ofFn t, List.ofFn t) a.2 = refConfig (List.ofFn t', List.ofFn t') a.2) :
    compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a =
      compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t' a := by
  have hA : atomCsP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a =
      atomCsP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t', List.ofFn t') a := by
    unfold atomCsP
    rw [h]
  have hAdm : AdmP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (J₀ := J₀) a =
      AdmP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t', List.ofFn t') a := by
    funext p q
    unfold AdmP
    rw [hA]
  have hL : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (J₀ := J₀) a =
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t', List.ofFn t') a := by
    funext p
    unfold fibreLawP
    rw [hAdm]
  have hM : ∀ l : J₀, atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l a =
      atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t' l a := by
    intro l
    unfold atomMatAtP atomMovesP
    rw [h]
  funext p q
  unfold compiledMLP
  rw [hL, hM]

/-- **The labelled list kernel of an atom of the compiled expression** at a tuple of tags. -/
def compiledKerL {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtomL (withReaders T.signature) (1 + 2 * N)) :
    List J₀ → List J₀ → List (Fin sd) → List (Fin sd) → Lp.K :=
  lkerL (sOf ρ) (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (forgetL a))

/-- The labelled kernel of an atom depends only on the tags at its references. -/
theorem compiledKerL_congr {kt : ℕ} (t t' : Fin kt → Fin d) (a : RefAtomL (withReaders T.signature) (1 + 2 * N))
    (h : refConfig (List.ofFn t, List.ofFn t) a.2.1 = refConfig (List.ofFn t', List.ofFn t') a.2.1) :
    compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a =
      compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t' a := by
  unfold compiledKerL
  rw [compiledMLP_congr ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t t' (forgetL a) h]

/-- **The labelled evaluation with the labelled strand matrices is the labelled list kernel of their kernels.** -/
theorem lvalB_compiledMLP_eq_lkval {kt : ℕ} (t : Fin kt → Fin d) {u v : List (Fin T.letters)}
    (e : RefExprL (withReaders T.signature) (1 + 2 * N) u v) (q : Path J₀ v)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) v) (p : Path J₀ u) (x : WordIdx (strandDim (d := sd) (sOf ρ)) u) :
    lvalB (fun a => compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (forgetL a)) e (q, y)
        (p, x) =
      PExpr.lkval (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t) e (List.ofFn q)
        (toListS (sOf ρ) v y) (List.ofFn p) (toListS (sOf ρ) u x) :=
  lvalB_eq_lkval (sOf ρ) (fun a => compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (forgetL
      a))
    (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
    (fun a p q y x => (lkerL_ofFn (sOf ρ)
      (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (forgetL a)) p q y x).symm) e q y p x

/-- **Tuples with the same raw key at the atoms of an expression give it the same labelled list kernel.** -/
theorem lkval_compiledKerL_eq_of_rawKey {kt : ℕ} {z z' : Fin kt → Fin d} {u v : List (Fin T.letters)}
    (e : RefExprL (withReaders T.signature) (1 + 2 * N) u v)
    (h : rawKey (PExpr.atoms e) z = rawKey (PExpr.atoms e) z') :
    PExpr.lkval (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z) e =
      PExpr.lkval (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z') e :=
  lkval_congr_atoms (sOf ρ) e fun a ha =>
    compiledKerL_congr ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z z' a
      (refConfig_eq_of_rawKey (PExpr.atoms e) h ha)

end Kernels

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
