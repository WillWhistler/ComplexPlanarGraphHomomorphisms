module

public import SymPlGH.Decision.Compile.Bal.OddCol.DecMaps
public import SymPlGH.Decision.Compile.Bal.Graded.DecCheck

/-!
# The answer tests of the blocks and of the comparisons at a completion

Section 44 (each path block of an original specified map is replaced by `f̃ = J_Y L(f) J_X^*`; for adjacent
letters the test is `b b^*`, and for adjacent letters or empty paths with at least one empty path it is `b`
itself) with Theorem 44.4, completeness direction.

* `OrigGen`: an original generator of the problem of the carriers, a map between right-nested words of carrier letters
  and empty leaves;
* `GradTab.tildeMap`: the block of an original generator at listed end and inner indices, read on the words of the
  input letters of its cut letters; `GradTab.liftCorner`: a comparison read on the input letters of its cut letters;
* `GradTab.decMaps`: the membership maps of the answer tests of the blocks of a list of original generators and of the
  comparisons;
* `GradTab.ansTestsAll_ok`: at a completion whose input letters are the cut letters of the bridges, with the original
  generators of the layout read by their slots, every membership of every answer test of the decoding reads one of these
  maps, and every identity of these tests holds when the blocks vanish at unequal irreducible strings.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

attribute [local instance] Bridges.fin

/-- The letter list of a code list of codes of the letter table is its object letter list. -/
theorem gclO_olc {s : Shape} {g : GPart} {l : List ℕ} (h : ∀ c ∈ l, c ≤ nO s g) : gclO s g l = olc l := by
  unfold gclO olc
  by_cases hl : l = []
  · subst hl
    simp
  · have hl' : l.length ≠ 0 := fun h0 => hl (List.length_eq_zero_iff.1 h0)
    simp only [hl', hl, ↓reduceIte]
    exact (List.map_congr_left fun c hc => by simp [h c hc]).trans (List.map_id l)

section Maps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

variable (G R D z O) in
/-- **An original generator** of the problem of the carriers (Section 43 and Theorem 44.2): a map
between right-nested words of
carrier letters and empty leaves. -/
structure OrigGen where
  lx : List (Option (Bool ⊕ Empty))
  ly : List (Option (Bool ⊕ Empty))
  φ : real (gl (woR G R D z O) (woD G R D z O)) (rnest lx) ⟶ real (gl (woR G R D z O) (woD G R D z O)) (rnest ly)

namespace GradTab

variable (T : GradTab G R D z O Gs) (hci : T.CutIns)

/-- **The block of an original generator** at listed end and inner indices, read on the words of the input letters
of its cut letters. -/
def tildeMap (og : OrigGen G R D z O) (i k : T.br.I) (p q : List T.br.I) :
    mreal T.gc T.inp (inWord T.gc T.inp ((GradRd.cutLsI T.br (Cut.flatW (rnest og.lx)) i k p).map hci.ιc)) ⟶
      mreal T.gc T.inp (inWord T.gc T.inp ((GradRd.cutLsI T.br (Cut.flatW (rnest og.ly)) i k q).map hci.ιc)) :=
  eqToHom (T.mreal_cutLsI hci _ i k p) ≫
    GradRd.tildeI T.br i k p q (Cut.listc (d := BalObj.monoidalDagger (extA G R D z O)) og.φ) ≫
      eqToHom (T.mreal_cutLsI hci _ i k q).symm

/-- **A comparison read on the input letters of its cut letters** (Section 44). -/
def liftCorner {U V : Word (Cut.CL T.br)} (h : real (Cut.Lc T.br) U ⟶ real (Cut.Lc T.br) V) :
    mreal T.gc T.inp (liftV T.gc T.inp (cutIn T.gc T.inp T.br hci.ιc) U) ⟶
      mreal T.gc T.inp (liftV T.gc T.inp (cutIn T.gc T.inp T.br hci.ιc) V) :=
  liftMV T.gc T.inp (cutIn T.gc T.inp T.br hci.ιc) hci.hZ h

/-- **The lists of inner indices of the paths through a word of `n` letters**: all lists of `n - 1` indices. -/
def idxLists : ℕ → List (List T.br.I)
  | 0 => [[]]
  | 1 => [[]]
  | n + 2 => (@Finset.univ T.br.I T.br.fin).toList.flatMap fun j => (idxLists (n + 1)).map (j :: ·)

/-- Every list of `n - 1` bridge indices occurs in the enumeration `idxLists n`. -/
theorem mem_idxLists : ∀ {n : ℕ} {p : List T.br.I}, p.length = n - 1 → p ∈ T.idxLists n
  | 0, p, h => by
    rw [List.length_eq_zero_iff.1 (show p.length = 0 by simpa using h)]
    exact List.mem_singleton_self _
  | 1, p, h => by
    rw [List.length_eq_zero_iff.1 (show p.length = 0 by simpa using h)]
    exact List.mem_singleton_self _
  | n + 2, [], h => absurd h (by simp)
  | n + 2, j :: p, h => by
    simp only [idxLists, List.mem_flatMap, List.mem_map]
    exact ⟨j, Finset.mem_toList.2 (@Finset.mem_univ _ T.br.fin j), p, mem_idxLists (by simpa using h), rfl⟩

/-- **The membership maps of the blocks of an original generator** at all end and inner indices. -/
def tildeMems (og : OrigGen G R D z O) : List (MemMap G R D z O) :=
  (@Finset.univ (T.br.I × T.br.I) (@instFintypeProd _ _ T.br.fin T.br.fin)).toList.flatMap fun ik =>
    (T.idxLists (Cut.flatW (rnest og.lx)).length).flatMap fun p =>
      (T.idxLists (Cut.flatW (rnest og.ly)).length).flatMap fun q =>
        T.ansMemMaps _ _ (T.tildeMap hci og ik.1 ik.2 p q)

/-- **The comparison `b b^*` at adjacent letters**, read on the input letters of its two cut letters. -/
def bbCmp (l l' : Bool ⊕ Empty) (i j k : T.br.I) :
    mreal T.gc T.inp (inWord T.gc T.inp [hci.ιc (.inl (l, i, j)), hci.ιc (.inl (l', j, k))]) ⟶
      mreal T.gc T.inp (inWord T.gc T.inp [hci.ιc (.inl (l, i, j)), hci.ιc (.inl (l', j, k))]) :=
  T.liftCorner hci (U := .tensor (.letter (.inl (l, i, j))) (.letter (.inl (l', j, k))))
    (V := .tensor (.letter (.inl (l, i, j))) (.letter (.inl (l', j, k))))
    ((BalObj.monoidalDagger (extA G R D z O)).adjoint (Cut.ins T.br [l] [l'] i j k) ≫ Cut.ins T.br [l] [l'] i j k)

/-- **The comparison `b` with an empty path on the left**, read on the input letters of its cut letters. -/
def belCmp (l : Bool ⊕ Empty) (i k : T.br.I) :
    mreal T.gc T.inp (inWord T.gc T.inp [hci.ιc (.inl (l, i, k))]) ⟶
      mreal T.gc T.inp (inWord T.gc T.inp [hci.ιc (.inr (i, i)), hci.ιc (.inl (l, i, k))]) :=
  T.liftCorner hci (U := .letter (.inl (l, i, k))) (V := .tensor (.letter (.inr (i, i))) (.letter (.inl (l, i, k))))
    (Cut.ins T.br [] [l] i i k)

/-- **The comparison `b` with an empty path on the right**, read on the input letters of its cut letters. -/
def bleCmp (l : Bool ⊕ Empty) (i k : T.br.I) :
    mreal T.gc T.inp (inWord T.gc T.inp [hci.ιc (.inl (l, i, k))]) ⟶
      mreal T.gc T.inp (inWord T.gc T.inp [hci.ιc (.inl (l, i, k)), hci.ιc (.inr (k, k))]) :=
  T.liftCorner hci (U := .letter (.inl (l, i, k))) (V := .tensor (.letter (.inl (l, i, k))) (.letter (.inr (k, k))))
    (Cut.ins T.br [l] [] i k k)

/-- **The comparison `b` of two empty paths**, read on the input letters of its cut letters. -/
def beeCmp (i : T.br.I) :
    mreal T.gc T.inp (inWord T.gc T.inp [hci.ιc (.inr (i, i))]) ⟶
      mreal T.gc T.inp (inWord T.gc T.inp [hci.ιc (.inr (i, i)), hci.ιc (.inr (i, i))]) :=
  T.liftCorner hci (U := .letter (.inr (i, i))) (V := .tensor (.letter (.inr (i, i))) (.letter (.inr (i, i))))
    (Cut.ins T.br [] [] i i i)

/-- **The membership maps of the comparisons** (Section 44): `b b^*` at adjacent letters, and `b` at a letter or an
empty path with an empty path. -/
def cmpMems : List (MemMap G R D z O) :=
  (@Finset.univ ((Bool ⊕ Empty) × (Bool ⊕ Empty) × T.br.I × T.br.I × T.br.I)
    (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ T.br.fin
      (@instFintypeProd _ _ T.br.fin T.br.fin))))).toList.flatMap (fun x =>
    T.ansMemMaps _ _ (T.bbCmp hci x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) ++
  (@Finset.univ ((Bool ⊕ Empty) × T.br.I × T.br.I)
    (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ T.br.fin T.br.fin))).toList.flatMap (fun x =>
    T.ansMemMaps _ _ (T.belCmp hci x.1 x.2.1 x.2.2) ++ T.ansMemMaps _ _ (T.bleCmp hci x.1 x.2.1 x.2.2)) ++
  (@Finset.univ T.br.I T.br.fin).toList.flatMap (fun i => T.ansMemMaps _ _ (T.beeCmp hci i))

/-- **The membership maps of the answer tests of the decoding**: the blocks of the original generators and the
comparisons. -/
def decMaps (gens : List (OrigGen G R D z O)) : List (MemMap G R D z O) :=
  gens.flatMap (T.tildeMems hci) ++ T.cmpMems hci

end GradTab

end Maps

/-! ### The answer tests at a completion -/

section Tests

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (sc : List ℂ) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)
  (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) (hci : T.CutIns)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ ms
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))

include hN hF hk hT in
/-- **An answer test of a map read by a form passes its readings** at the completion: its memberships read maps of any
list containing the membership maps of its answer test, and its identities hold when the map vanishes at unequal
irreducible strings. -/
theorem test_ok_of {es es' : List T.inp.ι} (hX : es ≠ []) (hY : es' ≠ []) {f : TM}
    {φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es')} (hφ : Rd f φ)
    (h0 : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es)).map (FactorsC.cl T.gc.Φ))).2 ≠
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es')).map (FactorsC.cl T.gc.Φ))).2 → φ = 0)
    {L : List (MemMap G R D z O)} (hL : ∀ μ ∈ T.ansMemMaps es es' φ, μ ∈ L) :
    (∀ m ∈ (ansTestOf (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (GP).ans
        (es.map fun e => (T.eZ.symm e).val) (es'.map fun e => (T.eZ.symm e).val) f).1, ∃ μ ∈ L, Rd m μ.2.2) ∧
      ∀ e ∈ (ansTestOf (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (GP).ans
        (es.map fun e => (T.eZ.symm e).val) (es'.map fun e => (T.eZ.symm e).val) f).2, (SS).IdOK (AA) e :=
  ⟨fun m hm => (T.ansTest_mems hz sc hN ex ms hF hk hT hX hY hφ m hm).imp fun μ h => ⟨hL μ h.1, h.2⟩,
    T.ansTest_ids hz sc hN ex ms hF hk hT hφ h0⟩

/-- The index of the bridge numbered `i`. -/
theorem eI_symm_val {i : ℕ} (hi : i < T.nI) : (T.eI.symm (T.eI ⟨i, hi⟩)).val = i := by simp

/-- The entry of the input letter of a cut letter of a carrier, as the first entry with its letter list. -/
theorem cutEnt_letter (l : Bool ⊕ Empty) (i k : T.br.I) :
    cutEnt (GP).ans (loC (GP).brg [carrierCode G R D z l] (T.eI.symm i).val (T.eI.symm k).val) =
      (T.eZ.symm (hci.ιc (.inl (l, i, k)))).val :=
  T.cutEnt_cutIns hz ms hci (.inl (l, i, k))

/-- The entry of the input letter of an empty path, as the first entry with its letter list. -/
theorem cutEnt_empty (i k : T.br.I) :
    cutEnt (GP).ans (loC (GP).brg [] (T.eI.symm i).val (T.eI.symm k).val) = (T.eZ.symm (hci.ιc (.inr (i, k)))).val :=
  T.cutEnt_cutIns hz ms hci (.inr (i, k))

include hN hF hk hT in
/-- **The answer tests of the comparisons pass their readings** at the completion (Section 44): their memberships read
membership maps of the comparisons, and they have no identities, the empty paths at a bridge having empty strings. -/
theorem cmpTests_ok {cs : List ℕ} (hcs : ∀ c ∈ cs, ∃ x, carrierCode G R D z x = c)
    (hv0 : ∀ i, T.inp.v (hci.ιc (.inr (i, i))) = []) :
    ∀ t ∈ compTestsT (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (GP).ans (GP).brg cs,
      (∀ m ∈ t.1, ∃ μ ∈ T.cmpMems hci, Rd m μ.2.2) ∧ ∀ e ∈ t.2, (SS).IdOK (AA) e := by
  have H := T.brg_rd hz sc hN ex ms hF hk hT
  have hb : (GP).brg.length = T.nI := T.length_brg_gpartOf hz F.k N₀ ms
  intro t ht
  unfold compTestsT at ht
  simp only [hb, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with (⟨c, hc, c', hc', i, hi, j, hj, k, hk', rfl⟩ | ⟨c, hc, i, hi, k, hk', ht⟩) | ⟨i, hi, rfl⟩
  · obtain ⟨l, rfl⟩ := hcs c hc
    obtain ⟨l', rfl⟩ := hcs c' hc'
    have hr := H.rd_insT [l] [l'] (T.eI ⟨i, hi⟩) (T.eI ⟨j, hj⟩) (T.eI ⟨k, hk'⟩)
    simp only [List.map_cons, List.map_nil, T.eI_symm_val] at hr
    have hφ : Rd (tcomp (tadj (insT (ltabOf (SS) (GP)) (GP).brg [carrierCode G R D z l] [carrierCode G R D z l']
        i j k)) (insT (ltabOf (SS) (GP)) (GP).brg [carrierCode G R D z l] [carrierCode G R D z l'] i j k))
        (T.bbCmp hci l l' (T.eI ⟨i, hi⟩) (T.eI ⟨j, hj⟩) (T.eI ⟨k, hk'⟩)) := by
      unfold bbCmp liftCorner liftMV
      exact Reads.eqToHom_conj _ _ (Reads.tcomp (Reads.tadj hr) hr)
    have e1 := T.cutEnt_letter hz (N₀ := N₀) ms hci l (T.eI ⟨i, hi⟩) (T.eI ⟨j, hj⟩)
    have e2 := T.cutEnt_letter hz (N₀ := N₀) ms hci l' (T.eI ⟨j, hj⟩) (T.eI ⟨k, hk'⟩)
    simp only [T.eI_symm_val] at e1 e2
    rw [e1, e2]
    have h := T.test_ok_of hz sc hN ex ms hF hk hT (es := [hci.ιc (.inl (l, T.eI ⟨i, hi⟩, T.eI ⟨j, hj⟩)),
      hci.ιc (.inl (l', T.eI ⟨j, hj⟩, T.eI ⟨k, hk'⟩))]) (es' := [hci.ιc (.inl (l, T.eI ⟨i, hi⟩, T.eI ⟨j, hj⟩)),
      hci.ιc (.inl (l', T.eI ⟨j, hj⟩, T.eI ⟨k, hk'⟩))]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hφ
      (fun h => absurd rfl h) (L := T.cmpMems hci) fun μ hμ => by
        unfold cmpMems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨(l, l', T.eI ⟨i, hi⟩,
          T.eI ⟨j, hj⟩, T.eI ⟨k, hk'⟩), Finset.mem_toList.2 (Finset.mem_univ _), hμ⟩))
    simpa using h
  · obtain ⟨l, rfl⟩ := hcs c hc
    have e1 := T.cutEnt_letter hz (N₀ := N₀) ms hci l (T.eI ⟨i, hi⟩) (T.eI ⟨k, hk'⟩)
    have e0 := T.cutEnt_empty hz (N₀ := N₀) ms hci (T.eI ⟨i, hi⟩) (T.eI ⟨i, hi⟩)
    have e3 := T.cutEnt_empty hz (N₀ := N₀) ms hci (T.eI ⟨k, hk'⟩) (T.eI ⟨k, hk'⟩)
    simp only [T.eI_symm_val] at e1 e0 e3
    rcases ht with rfl | rfl
    · have hr := H.rd_insT [] [l] (T.eI ⟨i, hi⟩) (T.eI ⟨i, hi⟩) (T.eI ⟨k, hk'⟩)
      simp only [List.map_cons, List.map_nil, T.eI_symm_val] at hr
      have hφ : Rd (insT (ltabOf (SS) (GP)) (GP).brg [] [carrierCode G R D z l] i i k)
          (T.belCmp hci l (T.eI ⟨i, hi⟩) (T.eI ⟨k, hk'⟩)) := by
        unfold belCmp liftCorner liftMV
        exact Reads.eqToHom_conj _ _ hr
      rw [e1, e0]
      have h := T.test_ok_of hz sc hN ex ms hF hk hT (es := [hci.ιc (.inl (l, T.eI ⟨i, hi⟩, T.eI ⟨k, hk'⟩))])
        (es' := [hci.ιc (.inr (T.eI ⟨i, hi⟩, T.eI ⟨i, hi⟩)), hci.ιc (.inl (l, T.eI ⟨i, hi⟩, T.eI ⟨k, hk'⟩))])
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hφ (fun h => absurd (by
          show (reducePath T.fac ((T.inp.v (hci.ιc (.inl (l, T.eI ⟨i, hi⟩, T.eI ⟨k, hk'⟩)))).map
              (FactorsC.cl T.gc.Φ))).2 = (reducePath T.fac ((T.inp.v (hci.ιc (.inr (T.eI ⟨i, hi⟩, T.eI ⟨i, hi⟩))) ++
              T.inp.v (hci.ιc (.inl (l, T.eI ⟨i, hi⟩, T.eI ⟨k, hk'⟩)))).map (FactorsC.cl T.gc.Φ))).2
          rw [hv0, List.nil_append]) h) (L := T.cmpMems hci) fun μ hμ => by
          unfold cmpMems
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(l, T.eI ⟨i, hi⟩,
            T.eI ⟨k, hk'⟩), Finset.mem_toList.2 (Finset.mem_univ _), List.mem_append_left _ hμ⟩))
      simpa using h
    · have hr := H.rd_insT [l] [] (T.eI ⟨i, hi⟩) (T.eI ⟨k, hk'⟩) (T.eI ⟨k, hk'⟩)
      simp only [List.map_cons, List.map_nil, T.eI_symm_val] at hr
      have hφ : Rd (insT (ltabOf (SS) (GP)) (GP).brg [carrierCode G R D z l] [] i k k)
          (T.bleCmp hci l (T.eI ⟨i, hi⟩) (T.eI ⟨k, hk'⟩)) := by
        unfold bleCmp liftCorner liftMV
        exact Reads.eqToHom_conj _ _ hr
      rw [e1, e3]
      have h := T.test_ok_of hz sc hN ex ms hF hk hT (es := [hci.ιc (.inl (l, T.eI ⟨i, hi⟩, T.eI ⟨k, hk'⟩))])
        (es' := [hci.ιc (.inl (l, T.eI ⟨i, hi⟩, T.eI ⟨k, hk'⟩)), hci.ιc (.inr (T.eI ⟨k, hk'⟩, T.eI ⟨k, hk'⟩))])
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hφ (fun h => absurd (by
          show (reducePath T.fac ((T.inp.v (hci.ιc (.inl (l, T.eI ⟨i, hi⟩, T.eI ⟨k, hk'⟩)))).map
              (FactorsC.cl T.gc.Φ))).2 = (reducePath T.fac ((T.inp.v (hci.ιc (.inl (l, T.eI ⟨i, hi⟩,
              T.eI ⟨k, hk'⟩))) ++ T.inp.v (hci.ιc (.inr (T.eI ⟨k, hk'⟩, T.eI ⟨k, hk'⟩)))).map
              (FactorsC.cl T.gc.Φ))).2
          rw [hv0, List.append_nil]) h) (L := T.cmpMems hci) fun μ hμ => by
          unfold cmpMems
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(l, T.eI ⟨i, hi⟩,
            T.eI ⟨k, hk'⟩), Finset.mem_toList.2 (Finset.mem_univ _), List.mem_append_right _ hμ⟩))
      simpa using h
  · have hr := H.rd_insT [] [] (T.eI ⟨i, hi⟩) (T.eI ⟨i, hi⟩) (T.eI ⟨i, hi⟩)
    simp only [List.map_nil, T.eI_symm_val] at hr
    have hφ : Rd (insT (ltabOf (SS) (GP)) (GP).brg [] [] i i i) (T.beeCmp hci (T.eI ⟨i, hi⟩)) := by
      unfold beeCmp liftCorner liftMV
      exact Reads.eqToHom_conj _ _ hr
    have e0 := T.cutEnt_empty hz (N₀ := N₀) ms hci (T.eI ⟨i, hi⟩) (T.eI ⟨i, hi⟩)
    simp only [T.eI_symm_val] at e0
    rw [e0]
    have h := T.test_ok_of hz sc hN ex ms hF hk hT (es := [hci.ιc (.inr (T.eI ⟨i, hi⟩, T.eI ⟨i, hi⟩))])
      (es' := [hci.ιc (.inr (T.eI ⟨i, hi⟩, T.eI ⟨i, hi⟩)), hci.ιc (.inr (T.eI ⟨i, hi⟩, T.eI ⟨i, hi⟩))])
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hφ (fun h => absurd (by
        show (reducePath T.fac ((T.inp.v (hci.ιc (.inr (T.eI ⟨i, hi⟩, T.eI ⟨i, hi⟩)))).map
            (FactorsC.cl T.gc.Φ))).2 = (reducePath T.fac ((T.inp.v (hci.ιc (.inr (T.eI ⟨i, hi⟩, T.eI ⟨i, hi⟩))) ++
            T.inp.v (hci.ιc (.inr (T.eI ⟨i, hi⟩, T.eI ⟨i, hi⟩)))).map (FactorsC.cl T.gc.Φ))).2
        rw [hv0, List.nil_append]) h) (L := T.cmpMems hci) fun μ hμ => by
        unfold cmpMems
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨T.eI ⟨i, hi⟩, Finset.mem_toList.2 (Finset.mem_univ _),
          hμ⟩)
    simpa using h


include hN hF hk hT in
/-- **The answer tests of the blocks of an original generator pass their readings** at the completion: their
memberships read membership maps of its blocks, and their identities hold when its blocks vanish at unequal
irreducible strings. -/
theorem blockTests_ok (og : OrigGen G R D z O) {lX lY : List ℕ} {f : TM}
    (hlX : og.lx.map (optCode (carrierCode G R D z)) = lX) (hlY : og.ly.map (optCode (carrierCode G R D z)) = lY)
    (hf : Rd f og.φ)
    (hvan : ∀ (i k : T.br.I) (p q : List T.br.I), p.length = (Cut.flatW (rnest og.lx)).length - 1 →
      q.length = (Cut.flatW (rnest og.ly)).length - 1 →
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 ≠
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 →
      GradRd.tildeI T.br i k p q (Cut.listc (d := BalObj.monoidalDagger (extA G R D z O)) og.φ) = 0) :
    ∀ t ∈ blockTestsT (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (GP).ans (GP).brg lX lY f,
      (∀ m ∈ t.1, ∃ μ ∈ T.tildeMems hci og, Rd m μ.2.2) ∧ ∀ e ∈ t.2, (SS).IdOK (AA) e := by
  have H := T.brg_rd hz sc hN ex ms hF hk hT
  have hb : (GP).brg.length = T.nI := T.length_brg_gpartOf hz F.k N₀ ms
  have hlc : ∀ x, carrierCode G R D z x ≠ 0 := by
    rintro (b | e)
    · simp [carrierCode]
    · exact e.elim
  have hfx : fltC lX = (Cut.flatW (rnest og.lx)).map (carrierCode G R D z) := by
    rw [← hlX]; exact fltC_codes hlc og.lx
  have hfy : fltC lY = (Cut.flatW (rnest og.ly)).map (carrierCode G R D z) := by
    rw [← hlY]; exact fltC_codes hlc og.ly
  intro t ht
  unfold blockTestsT at ht
  simp only [hb, List.mem_flatMap, List.mem_map, List.mem_range] at ht
  obtain ⟨i, hi, k, hk', p, hp, q, hq, rfl⟩ := ht
  rw [hfx, List.length_map] at hp
  rw [hfy, List.length_map] at hq
  obtain ⟨pI, hpl, rfl⟩ := GradRd.exists_idxList T.eI hp
  obtain ⟨qI, hql, rfl⟩ := GradRd.exists_idxList T.eI hq
  have hrd := H.rd_tildeI hlc og.lx og.ly (T.eI ⟨i, hi⟩) (T.eI ⟨k, hk'⟩) hpl hql hf
  simp only [T.eI_symm_val, hlX, hlY] at hrd
  have hφ : Rd (tildeT (ltabOf (SS) (GP)) (GP).brg lX lY i k (pI.map fun j => (T.eI.symm j).val)
      (qI.map fun j => (T.eI.symm j).val) f) (T.tildeMap hci og (T.eI ⟨i, hi⟩) (T.eI ⟨k, hk'⟩) pI qI) := by
    unfold tildeMap
    exact Reads.eqToHom_conj _ _ hrd
  have e1 := T.pathEnts_cutIns hz (N₀ := N₀) ms hci (Cut.flatW (rnest og.lx)) (T.eI ⟨i, hi⟩) (T.eI ⟨k, hk'⟩) pI hpl
  have e2 := T.pathEnts_cutIns hz (N₀ := N₀) ms hci (Cut.flatW (rnest og.ly)) (T.eI ⟨i, hi⟩) (T.eI ⟨k, hk'⟩) qI hql
  simp only [T.eI_symm_val] at e1 e2
  rw [hfx, hfy, e1, e2]
  refine T.test_ok_of hz sc hN ex ms hF hk hT (fun h => GradRd.cutLsI_ne_nil _ _ _ _ _ (List.map_eq_nil_iff.1 h))
    (fun h => GradRd.cutLsI_ne_nil _ _ _ _ _ (List.map_eq_nil_iff.1 h)) hφ (fun h => ?_) fun μ hμ => ?_
  · unfold tildeMap
    rw [hvan _ _ _ _ hpl hql h]
    simp
  · unfold tildeMems
    exact List.mem_flatMap.2 ⟨(T.eI ⟨i, hi⟩, T.eI ⟨k, hk'⟩), Finset.mem_toList.2 (Finset.mem_univ _),
      List.mem_flatMap.2 ⟨pI, T.mem_idxLists hpl, List.mem_flatMap.2 ⟨qI, T.mem_idxLists hql, hμ⟩⟩⟩

include hN hF hk hT in
/-- **The answer tests of the decoding pass their readings** at the completion: their memberships read membership maps
of the blocks of the original generators or of the comparisons, and their identities hold when the blocks vanish at
unequal irreducible strings. -/
theorem ansTestsAll_ok (gens : List (OrigGen G R D z O)) {lay : Cols.ColsLayout}
    (hcs : ∀ c ∈ origCodes lay, ∃ x, carrierCode G R D z x = c)
    (hgens : ∀ e ∈ origGens lay, ∃ og ∈ gens, og.lx.map (optCode (carrierCode G R D z)) = olc e.1 ∧
      og.ly.map (optCode (carrierCode G R D z)) = olc e.2.1 ∧ Rd (LTab.tslot (olc e.1) (olc e.2.1) e.2.2) og.φ)
    (hv0 : ∀ i, T.inp.v (hci.ιc (.inr (i, i))) = [])
    (hvan : ∀ og ∈ gens, ∀ (i k : T.br.I) (p q : List T.br.I), p.length = (Cut.flatW (rnest og.lx)).length - 1 →
      q.length = (Cut.flatW (rnest og.ly)).length - 1 →
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 ≠
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 →
      GradRd.tildeI T.br i k p q (Cut.listc (d := BalObj.monoidalDagger (extA G R D z O)) og.φ) = 0) :
    ∀ t ∈ ansTestsAll (SS) (GP) lay,
      (∀ m ∈ t.1, ∃ μ ∈ T.decMaps hci gens, Rd m μ.2.2) ∧ ∀ e ∈ t.2, (SS).IdOK (AA) e := by
  have hO := T.nO_gpart hz sc s₀ hN ex ms (by rw [hF.dims])
  have hcode : ∀ c ∈ origCodes lay, c ≤ nO (SS) (GP) := by
    intro c hc
    obtain ⟨x, rfl⟩ := hcs c hc
    rcases x with b | e
    · rw [hO]
      have h1 := hT.two
      have h2 := Bool.toNat_le b
      simp only [carrierCode]
      omega
    · exact e.elim
  have hgo : ∀ e ∈ origGens lay, gclO (SS) (GP) e.1 = olc e.1 ∧ gclO (SS) (GP) e.2.1 = olc e.2.1 := by
    intro e he
    refine ⟨gclO_olc fun c hc => hcode c ?_, gclO_olc fun c hc => hcode c ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, List.mem_append_left _ hc⟩))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, List.mem_append_right _ hc⟩))
  intro t ht
  unfold ansTestsAll at ht
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨e', he', ht⟩ := List.mem_flatMap.1 ht
    unfold genForms at he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨og, hog, h1, h2, h3⟩ := hgens e he
    obtain ⟨g1, g2⟩ := hgo e he
    simp only [g1, g2] at ht
    obtain ⟨hm, hi⟩ := T.blockTests_ok hz sc hN ex ms hF hk hT hci og h1 h2 h3 (hvan og hog) t ht
    exact ⟨fun m hmt => (hm m hmt).imp fun μ h => ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨og, hog, h.1⟩), h.2⟩,
      hi⟩
  · obtain ⟨hm, hi⟩ := T.cmpTests_ok hz sc hN ex ms hF hk hT hci hcs hv0 t ht
    exact ⟨fun m hmt => (hm m hmt).imp fun μ h => ⟨List.mem_append_right _ h.1, h.2⟩, hi⟩

end GradTab

end Tests

end SymPlGH.Decision.Compile.Bal.OddCol
