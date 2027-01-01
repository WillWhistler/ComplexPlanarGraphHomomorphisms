module

public import SymPlGH.Decision.Compile.Bal.OddCol.DecSlotsOK
public import SymPlGH.Decision.Compile.Bal.OddCol.ExtRead
public import SymPlGH.Decision.Compile.Bal.OrdPal.Frt
public import SymPlGH.Decision.Mixed.Pass
public import SymPlGH.Decision.Compile.Bal.BimChart

/-!
# The decoded values of the decoding tests

Section 43 with Section 44: the decoded value of a decoding test at a matrix `M` is
`N (I_m ⊗ M ⊗ I_n) R`, with `N`, `R` the matrices of its two decoding slots. At a completion whose further identities
hold, the decoding slots hold the values of the factors (`mat_decSlot`), and the decoded value is the reading of the
map after the tested block, the whiskered block and the map before it, between the decoding slot and the column
(`sandF_whisker`, `sandF_comp`: the decoded value of a composite, read in any flat reading).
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

/-! ### The matrices of the decoding slots -/

/-- **A decoding slot holds the value of its token list**: when the further identities of the shape hold and the
token list pushes `F` with the sizes `r`, `c`, its decoding slot has these sizes and the matrix `F` on its box. -/
theorem mat_decSlot {S : Shape} {A : ℕ → FM} (hEx : S.Extra A) {ts : List MTok} {k : ℕ}
    (hk : decSlot S ts = some k) {r c : ℕ} {F : FM} (hP : Pushes (S.mat A) S.rows S.cols ts (r, c, F)) :
    S.rows k = r ∧ S.cols k = c ∧ S.mat A k = fbox r c F := by
  obtain ⟨a, b, F', G', h1, h2, h3⟩ := hEx _ (decSlot_mem hk)
  have e1 := mres_of_pushes (Pushes.slot (mat := S.mat A) (rows := S.rows) (cols := S.cols) k 0)
  rw [h1] at e1
  simp only [Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl, rfl⟩ := e1
  rw [mres_of_pushes hP] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  refine ⟨rfl, rfl, ?_⟩
  rw [← h3, fbox_of_boxed (RowsEnc.boxed_mat k)]

/-! ### Decoded values in a flat reading -/

section Flat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C} (r : FlatCat d)

/-- **A decoded value moves through composition** in a flat reading: `L read(p ; b ; q) R` is the value at `b` of the
outer factors `L read q` and `read p R`. -/
theorem sandF_comp (a c : ℕ) (Lm Rm : FM) {X P Q Y : C} (p : X ⟶ P) (b : P ⟶ Q) (q : Q ⟶ Y) :
    fmul a (r.osz Y) c Lm (fmul (r.osz Y) (r.osz X) c (r.read (p ≫ b ≫ q)) Rm) =
      fmul a (r.osz Q) c (fmul a (r.osz Y) (r.osz Q) Lm (r.read q))
        (fmul (r.osz Q) (r.osz P) c (r.read b) (fmul (r.osz P) (r.osz X) c (r.read p) Rm)) := by
  simp only [r.read_comp, mL, FlatCat.osz, fmul_assoc]

/-- **A decoded value at a whiskered map is a value beside identities** in a flat reading:
`L read(X (h Z)) R = L (I_X ⊗ read h ⊗ I_Z) R` when `L` and `R` are read after and before maps. -/
theorem sandF_whisker (a c : ℕ) (Lm Rm : FM) {X Z P Q W W' : C} (post : X ⊗ (Q ⊗ Z) ⟶ W')
    (pre : W ⟶ X ⊗ (P ⊗ Z)) (h : P ⟶ Q) :
    fmul a (r.osz (X ⊗ (Q ⊗ Z))) c (fmul a (r.osz W') (r.osz (X ⊗ (Q ⊗ Z))) Lm (r.read post))
        (fmul (r.osz (X ⊗ (Q ⊗ Z))) (r.osz (X ⊗ (P ⊗ Z))) c (r.read (X ◁ (h ▷ Z)))
          (fmul (r.osz (X ⊗ (P ⊗ Z))) (r.osz W) c (r.read pre) Rm)) =
      fmul a (r.osz X * (r.osz Q * r.osz Z)) c (fmul a (r.osz W') (r.osz X * (r.osz Q * r.osz Z)) Lm (r.read post))
        (fmul (r.osz X * (r.osz Q * r.osz Z)) (r.osz X * (r.osz P * r.osz Z)) c
          (fkronI (r.osz X) (r.osz Z) (r.osz Q) (r.osz P) (r.read h))
          (fmul (r.osz X * (r.osz P * r.osz Z)) (r.osz W) c (r.read pre) Rm)) := by
  have e1 := r.read_id_mul post
  have e2 := r.read_mul_id pre
  have ek := r.read_whisker_kron X Z h
  simp only [mL, kL, iL, r.ol_tensor, szL_append] at e1 e2 ek
  simp only [ek, FlatCat.osz, r.ol_tensor, szL_append]
  have e1' : ∀ (k : ℕ) (Y : FM), fmul (szL r.dim (r.ol W'))
      (szL r.dim (r.ol X) * (szL r.dim (r.ol Q) * szL r.dim (r.ol Z))) k (r.read post)
      (fmul (szL r.dim (r.ol X) * (szL r.dim (r.ol Q) * szL r.dim (r.ol Z)))
        (szL r.dim (r.ol X) * (szL r.dim (r.ol Q) * szL r.dim (r.ol Z))) k
        (r.fP (r.ol X ++ (r.ol Q ++ r.ol Z))) Y) =
      fmul (szL r.dim (r.ol W')) (szL r.dim (r.ol X) * (szL r.dim (r.ol Q) * szL r.dim (r.ol Z)))
        k (r.read post) Y := fun k Y => by
    rw [← fmul_assoc, e1]
  have e2' : ∀ (k : ℕ) (Y : FM), fmul (szL r.dim (r.ol X) * (szL r.dim (r.ol P) * szL r.dim (r.ol Z)))
      (szL r.dim (r.ol X) * (szL r.dim (r.ol P) * szL r.dim (r.ol Z))) k
      (r.fP (r.ol X ++ (r.ol P ++ r.ol Z)))
      (fmul (szL r.dim (r.ol X) * (szL r.dim (r.ol P) * szL r.dim (r.ol Z))) (szL r.dim (r.ol W))
        k (r.read pre) Y) =
      fmul (szL r.dim (r.ol X) * (szL r.dim (r.ol P) * szL r.dim (r.ol Z))) (szL r.dim (r.ol W))
        k (r.read pre) Y := fun k Y => by
    rw [← fmul_assoc, e2]
  simp only [fmul_assoc]
  rw [e1', e2']
  rfl

end Flat

/-- `sandF_comp` in the flat reading of balanced data. -/
theorem sandB_comp (Db : BalData) (a c : ℕ) (Lm Rm : FM) {X P Q Y : BalObj Db.A} (p : X ⟶ P) (b : P ⟶ Q)
    (q : Q ⟶ Y) :
    fmul a (Db.flatCat.osz Y) c Lm (fmul (Db.flatCat.osz Y) (Db.flatCat.osz X) c (Db.flatCat.read (p ≫ b ≫ q)) Rm) =
      fmul a (Db.flatCat.osz Q) c (fmul a (Db.flatCat.osz Y) (Db.flatCat.osz Q) Lm (Db.flatCat.read q))
        (fmul (Db.flatCat.osz Q) (Db.flatCat.osz P) c (Db.flatCat.read b)
          (fmul (Db.flatCat.osz P) (Db.flatCat.osz X) c (Db.flatCat.read p) Rm)) :=
  sandF_comp Db.flatCat a c Lm Rm p b q

/-- `sandF_whisker` in the flat reading of balanced data. -/
theorem sandB_whisker (Db : BalData) (a c : ℕ) (Lm Rm : FM) {X Z P Q W W' : BalObj Db.A}
    (post : X ⊗ (Q ⊗ Z) ⟶ W') (pre : W ⟶ X ⊗ (P ⊗ Z)) (h : P ⟶ Q) :
    fmul a (Db.flatCat.osz (X ⊗ (Q ⊗ Z))) c
        (fmul a (Db.flatCat.osz W') (Db.flatCat.osz (X ⊗ (Q ⊗ Z))) Lm (Db.flatCat.read post))
        (fmul (Db.flatCat.osz (X ⊗ (Q ⊗ Z))) (Db.flatCat.osz (X ⊗ (P ⊗ Z))) c (Db.flatCat.read (X ◁ (h ▷ Z)))
          (fmul (Db.flatCat.osz (X ⊗ (P ⊗ Z))) (Db.flatCat.osz W) c (Db.flatCat.read pre) Rm)) =
      fmul a (Db.flatCat.osz X * (Db.flatCat.osz Q * Db.flatCat.osz Z)) c
        (fmul a (Db.flatCat.osz W') (Db.flatCat.osz X * (Db.flatCat.osz Q * Db.flatCat.osz Z)) Lm
          (Db.flatCat.read post))
        (fmul (Db.flatCat.osz X * (Db.flatCat.osz Q * Db.flatCat.osz Z))
          (Db.flatCat.osz X * (Db.flatCat.osz P * Db.flatCat.osz Z)) c
          (fkronI (Db.flatCat.osz X) (Db.flatCat.osz Z) (Db.flatCat.osz Q) (Db.flatCat.osz P) (Db.flatCat.read h))
          (fmul (Db.flatCat.osz X * (Db.flatCat.osz P * Db.flatCat.osz Z)) (Db.flatCat.osz W) c
            (Db.flatCat.read pre) Rm)) :=
  sandF_whisker Db.flatCat a c Lm Rm post pre h

/-! ### The blocks of the encodings are readings -/

section Blocks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

/-- **The value of a block of an encoding is a reading** of a map from the general word of the codes to the word of
the block (`SkelFacts.enc`). -/
theorem blkVal_cornerRd (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) {tl₀ : List DSlot}
    {ex₀ : List (List MTok × List MTok)} {bas : List ℕ}
    (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ ex₀) (A := s₀.extendA A₀ tl₀) bas) {cs : List ℕ} {q : BlkD}
    (hq : q ∈ encBlocks s₀ bas cs) :
    CornerRd G R D hz (s₀.gl' (s₀.canonG cs)) (blkNl s₀ q.1 q.2.1) (hF.blkVal hk hb₀ cs q) := by
  obtain ⟨hX, hY, -⟩ := (hF.enc tl₀ ex₀ bas hk hb₀ cs q hq).choose_spec.choose_spec.choose_spec
  refine ⟨_, _, (hF.enc tl₀ ex₀ bas hk hb₀ cs q hq).choose_spec.choose_spec.choose, hX, hY, ?_⟩
  simp only [SkelFacts.blkVal, hq, ↓reduceDIte]

end Blocks

/-! ### The decoded values of the decoding tests at a completion -/

section Decoded

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (hci : T.CutIns)

local notation "FC" => BalData.flatCat (extData G R D hz O)
local notation "XR" => real (gl (extR G R D z O) (extD G R D z O))
local notation "WR" => real (gl (woR G R D z O) (woD G R D z O))

/-- **The value of the decoding** at a column word `lx`, the tested word `ly`, end indices `i`, `k`, inner indices
`p`, `q`, complete reductions `P`, a summand `u` of the source, a summand `v` of the target and a map `g` of the
realized category between their words: `M_ℓ read(pre; D_i ◁ (g ▷ V D'_k); post) c` (Section 44). -/
def decVal (rℓ : ℕ) (Mℓ cv : FM) (lx ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (p q : List T.br.I)
    (P : T.AnsPaths ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc)
      ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))
    (u : (T.ansSrc P).ι) (v : (T.ansTgt P).ι)
    (g : real (gl R D) ((T.ansSrc P).P u) ⟶ real (gl R D) ((T.ansTgt P).P v)) : FM :=
  fmul rℓ ((FC).osz (WR (rnest ly))) 1 Mℓ (fmul ((FC).osz (WR (rnest ly))) ((FC).osz (WR (rnest lx))) 1
    ((FC).read (T.preMap hci lx i k p P u (T.srcS P u) ≫
      T.br.Db i ◁ (extCast G R D z O ((extΦ G R D z O).map g) ▷
        ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)) ≫
      T.postMap hci ly i k q P v (T.tgtS P v))) cv)

/-- **The value of the decoding beside the identities**: the decoding slot and the map after the tested block, the
reading of `g` beside the identities of the bridge letters and the strand, and the map before the tested block with
the column. -/
theorem decVal_eq (rℓ : ℕ) (Mℓ cv : FM) (lx ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (p q : List T.br.I)
    (P : T.AnsPaths ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc)
      ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))
    (u : (T.ansSrc P).ι) (v : (T.ansTgt P).ι)
    (g : real (gl R D) ((T.ansSrc P).P u) ⟶ real (gl R D) ((T.ansTgt P).P v)) :
    T.decVal hz hci rℓ Mℓ cv lx ly i k p q P u v g =
      fmul rℓ ((FC).osz (T.br.Db i) * ((FC).osz (XR ((T.ansTgt P).P v)) *
          (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k))) 1
        (fmul rℓ ((FC).osz (WR (rnest ly))) ((FC).osz (T.br.Db i) * ((FC).osz (XR ((T.ansTgt P).P v)) *
            (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k))) Mℓ
          ((FC).read (T.postMap hci ly i k q P v (T.tgtS P v))))
        (fmul ((FC).osz (T.br.Db i) * ((FC).osz (XR ((T.ansTgt P).P v)) *
            (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)))
          ((FC).osz (T.br.Db i) * ((FC).osz (XR ((T.ansSrc P).P u)) *
            (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k))) 1
          (fkronI ((FC).osz (T.br.Db i)) ((FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k))
            ((FC).osz (XR ((T.ansTgt P).P v))) ((FC).osz (XR ((T.ansSrc P).P u)))
            ((FC).read (extCast G R D z O ((extΦ G R D z O).map g))))
          (fmul ((FC).osz (T.br.Db i) * ((FC).osz (XR ((T.ansSrc P).P u)) *
              (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k))) ((FC).osz (WR (rnest lx))) 1
            ((FC).read (T.preMap hci lx i k p P u (T.srcS P u))) cv)) := by
  unfold decVal
  rw [sandB_comp, sandB_whisker]

end GradTab

end Decoded

/-! ### Decoded values through the decoding slots -/

/-- **The decoded value through two decoding slots**: when the left slot of a test holds `L` with `r` rows and the
right slot holds `R` with one column, the decoded value of `M` is `L (I_m ⊗ M ⊗ I_n) R`. -/
theorem decodeF_slots {S : Shape} {A : ℕ → FM} {t : TestSpec} (M : FM) {rℓ m n rq rp : ℕ} {LV RV : FM}
    (hr : S.rows t.2.1.2 = rℓ) (hc : S.cols t.2.1.1 = 1) (hl : S.mat A t.2.1.2 = fbox rℓ (m * (rq * n)) LV)
    (hR : S.mat A t.2.1.1 = fbox (m * (rp * n)) 1 RV) (hm : t.2.2.1.1 = m) (hn : t.2.2.1.2 = n)
    (hq : S.csz (S.rl (S.odec t.1.2.1) ++ S.sl (S.canonS t.1.2.2)) = rq)
    (hp : S.csz (S.rl (S.odec t.1.1.1) ++ S.sl (S.canonS t.1.1.2)) = rp) :
    S.decodeF A t M =
      fmul rℓ (m * (rq * n)) 1 LV (fmul (m * (rq * n)) (m * (rp * n)) 1 (fkronI m n rq rp M) RV) := by
  unfold Shape.decodeF
  rw [hr, hc, hl, hR, hm, hn, hq, hp, fmul_fbox_left, fmul_fbox_right]

/-- **The blocks beside identities meet the tested matrix**: `(L (I ⊗ E_q^† ⊗ I)) (I ⊗ M ⊗ I) ((I ⊗ E_p ⊗ I) R)
= L (I ⊗ E_q^† M E_p ⊗ I) R`. -/
theorem fmul_decAssoc (rℓ m n cq rq rp cp : ℕ) (Lp Eq M Ep Rp : FM) :
    fmul rℓ (m * (rq * n)) 1 (fmul rℓ (m * (cq * n)) (m * (rq * n)) Lp (fkronI m n cq rq (fadj rq cq Eq)))
        (fmul (m * (rq * n)) (m * (rp * n)) 1 (fkronI m n rq rp M)
          (fmul (m * (rp * n)) (m * (cp * n)) 1 (fkronI m n rp cp Ep) Rp)) =
      fmul rℓ (m * (cq * n)) 1 Lp (fmul (m * (cq * n)) (m * (cp * n)) 1
        (fkronI m n cq cp (fmul cq rq cp (fadj rq cq Eq) (fmul rq rp cp M Ep))) Rp) := by
  rw [fmul_assoc, ← fmul_assoc (m * (rq * n)) (m * (rp * n)) (m * (cp * n)) 1, fmul_fkronI,
    ← fmul_assoc (m * (cq * n)) (m * (rq * n)) (m * (cp * n)) 1, fmul_fkronI]

/-- `fmul_decAssoc` with the product of the blocks and the tested matrix named. -/
theorem fmul_decAssoc_of (rℓ m n cq rq rp cp : ℕ) (Lp Eq M Ep Rp Gm : FM)
    (hG : fmul cq rq cp (fadj rq cq Eq) (fmul rq rp cp M Ep) = Gm) :
    fmul rℓ (m * (rq * n)) 1 (fmul rℓ (m * (cq * n)) (m * (rq * n)) Lp (fkronI m n cq rq (fadj rq cq Eq)))
        (fmul (m * (rq * n)) (m * (rp * n)) 1 (fkronI m n rq rp M)
          (fmul (m * (rp * n)) (m * (cp * n)) 1 (fkronI m n rp cp Ep) Rp)) =
      fmul rℓ (m * (cq * n)) 1 Lp (fmul (m * (cq * n)) (m * (cp * n)) 1 (fkronI m n cq cp Gm) Rp) := by
  rw [fmul_decAssoc, hG]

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
  {tl₀ : List DSlot} {ex₀ : List (List MTok × List MTok)} {bas : List ℕ}
  (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ ex₀) (A := s₀.extendA A₀ tl₀) bas)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ ms
local notation "FC" => BalData.flatCat (extData G R D hz O)
local notation "XR" => real (gl (extR G R D z O) (extD G R D z O))
local notation "WR" => real (gl (woR G R D z O) (woD G R D z O))

/-- **The decoded value through the slots of the factors** (Section 44): when the tested space of a test
is the pair of blocks `pb`, `qb` of the encodings of the words of two summands, the identities beside it are those of
the bridge letter and of the strand followed by the second bridge letter, and its slots hold the values of the factors,
its decoded value at every reading `M` between the words of the blocks is the value of the decoding at a map of the
realized category between the summand words. -/
theorem decodeF_eq_decVal {rℓ : ℕ} {Mℓ cvy : FM} {lx ly : List (Option (Bool ⊕ Empty))} {i k : T.br.I}
    {p q : List T.br.I}
    (h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2)
    (u : (T.ansSrc (T.ansPaths h)).ι) (v : (T.ansTgt (T.ansPaths h)).ι) {pb qb : BlkD}
    (hpb : pb ∈ encBlocks s₀ bas ((FC).ol (XR ((T.ansSrc (T.ansPaths h)).P u))))
    (hqb : qb ∈ encBlocks s₀ bas ((FC).ol (XR ((T.ansTgt (T.ansPaths h)).P v)))) {t : TestSpec}
    (ht1 : t.1 = ((pb.1, pb.2.1), (qb.1, qb.2.1)))
    (ht2 : t.2.2.1 = ((FC).osz (T.br.Db i),
      (FC).osz ((Spaces.Graded.strS T.gc.ltr (T.ansPaths h).PM.last).V ⊗ T.br.Db' k)))
    (rL : (SS).rows t.2.1.2 = rℓ) (cR : (SS).cols t.2.1.1 = 1)
    (mL : (SS).mat (AA) t.2.1.2 = fbox rℓ ((FC).osz (T.br.Db i) * (s₀.csz (blkNl s₀ qb.1 qb.2.1) *
        (FC).osz ((Spaces.Graded.strS T.gc.ltr (T.ansPaths h).PM.last).V ⊗ T.br.Db' k)))
      (T.decFacLV hz hci hF hk hb₀ rℓ Mℓ ly i k q (T.ansPaths h) v qb))
    (mR : (SS).mat (AA) t.2.1.1 = fbox ((FC).osz (T.br.Db i) * (s₀.csz (blkNl s₀ pb.1 pb.2.1) *
        (FC).osz ((Spaces.Graded.strS T.gc.ltr (T.ansPaths h).PM.last).V ⊗ T.br.Db' k))) 1
      (T.decFacRV hz hci hF hk hb₀ cvy lx i k p (T.ansPaths h) u pb)) {M : FM}
    (hM : CornerRd G R D hz ((SS).rl ((SS).odec t.1.1.1) ++ (SS).sl ((SS).canonS t.1.1.2))
      ((SS).rl ((SS).odec t.1.2.1) ++ (SS).sl ((SS).canonS t.1.2.2)) M) :
    ∃ g : real (gl R D) ((T.ansSrc (T.ansPaths h)).P u) ⟶ real (gl R D) ((T.ansTgt (T.ansPaths h)).P v),
      (SS).decodeF (AA) t M = T.decVal hz hci rℓ Mℓ cvy lx ly i k p q (T.ansPaths h) u v g := by
  -- the reading between the words of the blocks
  have hM' : CornerRd G R D hz (blkNl s₀ pb.1 pb.2.1) (blkNl s₀ qb.1 qb.2.1) M := by
    have h₁ : CornerRd G R D hz (blkNl (SS) t.1.1.1 t.1.1.2) (blkNl (SS) t.1.2.1 t.1.2.2) M := hM
    rw [ht1] at h₁
    have h₂ : CornerRd G R D hz (blkNl (SS) pb.1 pb.2.1) (blkNl (SS) qb.1 qb.2.1) M := h₁
    rwa [Shape.blkNl_extend_fillUniv, Shape.blkNl_extend_fillUniv] at h₂
  have hG := cornerRd_comp G R D hz (cornerRd_comp G R D hz (blkVal_cornerRd hF hk hb₀ hpb) hM')
    (cornerRd_adjoint G R D hz (blkVal_cornerRd hF hk hb₀ hqb))
  have hcu : s₀.gl' (s₀.canonG ((FC).ol (XR ((T.ansSrc (T.ansPaths h)).P u)))) =
      gcodes (bimE G R D z) ((T.ansSrc (T.ansPaths h)).P u) := by
    rw [ol_extGl (G := G) (R := R) (D := D) O hz]
    exact gl_canonG' _ (gcodes_ne _) fun c hc => by rw [hF.dims]; exact gcodes_le_bimDims G R D _ c hc
  have hcv : s₀.gl' (s₀.canonG ((FC).ol (XR ((T.ansTgt (T.ansPaths h)).P v)))) =
      gcodes (bimE G R D z) ((T.ansTgt (T.ansPaths h)).P v) := by
    rw [ol_extGl (G := G) (R := R) (D := D) O hz]
    exact gl_canonG' _ (gcodes_ne _) fun c hc => by rw [hF.dims]; exact gcodes_le_bimDims G R D _ c hc
  rw [hcu, hcv] at hG
  obtain ⟨g, hg⟩ := exists_bimRead_of_cornerRd G R D z hz hG
  refine ⟨g, ?_⟩
  -- the sizes of the words in the realization
  have hsu : (FC).osz (XR ((T.ansSrc (T.ansPaths h)).P u)) =
      bimSz G R D hz (gcodes (bimE G R D z) ((T.ansSrc (T.ansPaths h)).P u)) := by
    rw [← csz_canonG_osz hz O hF, hcu, csz_eq_bimSz G R D hz hF.dims hF.kdim]
  have hsv : (FC).osz (XR ((T.ansTgt (T.ansPaths h)).P v)) =
      bimSz G R D hz (gcodes (bimE G R D z) ((T.ansTgt (T.ansPaths h)).P v)) := by
    rw [← csz_canonG_osz hz O hF, hcv, csz_eq_bimSz G R D hz hF.dims hF.kdim]
  have hsp : s₀.csz (blkNl s₀ pb.1 pb.2.1) = bimSz G R D hz (blkNl s₀ pb.1 pb.2.1) :=
    csz_eq_bimSz G R D hz hF.dims hF.kdim _
  have hsq : s₀.csz (blkNl s₀ qb.1 qb.2.1) = bimSz G R D hz (blkNl s₀ qb.1 qb.2.1) :=
    csz_eq_bimSz G R D hz hF.dims hF.kdim _
  -- the tested matrix between the blocks is the reading of `g`
  have hGm : fmul ((FC).osz (XR ((T.ansTgt (T.ansPaths h)).P v))) (s₀.csz (blkNl s₀ qb.1 qb.2.1))
      ((FC).osz (XR ((T.ansSrc (T.ansPaths h)).P u)))
      (fadj (s₀.csz (blkNl s₀ qb.1 qb.2.1)) ((FC).osz (XR ((T.ansTgt (T.ansPaths h)).P v)))
        (hF.blkVal hk hb₀ ((FC).ol (XR ((T.ansTgt (T.ansPaths h)).P v))) qb))
      (fmul (s₀.csz (blkNl s₀ qb.1 qb.2.1)) (s₀.csz (blkNl s₀ pb.1 pb.2.1))
        ((FC).osz (XR ((T.ansSrc (T.ansPaths h)).P u))) M
        (hF.blkVal hk hb₀ ((FC).ol (XR ((T.ansSrc (T.ansPaths h)).P u))) pb)) =
      (FC).read (extCast G R D z O ((extΦ G R D z O).map g)) := by
    rw [extCast, FlatCat.read_eqToHom]
    show _ = (extData G R D hz O).bread ((extΦ G R D z O).map g)
    rw [← bimRead_eq_extRead O hz g, hg, hsu, hsv, hsp, hsq]
  have hq : (SS).csz ((SS).rl ((SS).odec t.1.2.1) ++ (SS).sl ((SS).canonS t.1.2.2)) =
      s₀.csz (blkNl s₀ qb.1 qb.2.1) := by
    show (SS).csz (blkNl (SS) t.1.2.1 t.1.2.2) = _
    rw [ht1]
    show (SS).csz (blkNl (SS) qb.1 qb.2.1) = _
    rw [Shape.blkNl_extend_fillUniv]
    rfl
  have hp : (SS).csz ((SS).rl ((SS).odec t.1.1.1) ++ (SS).sl ((SS).canonS t.1.1.2)) =
      s₀.csz (blkNl s₀ pb.1 pb.2.1) := by
    show (SS).csz (blkNl (SS) t.1.1.1 t.1.1.2) = _
    rw [ht1]
    show (SS).csz (blkNl (SS) pb.1 pb.2.1) = _
    rw [Shape.blkNl_extend_fillUniv]
    rfl
  refine (decodeF_slots M rL cR mL mR (congrArg Prod.fst ht2) (congrArg Prod.snd ht2) hq hp).trans ?_
  refine (fmul_decAssoc_of rℓ _ _ _ _ _ _ _ _ M _ _ _ hGm).trans ?_
  exact Eq.symm (T.decVal_eq hz hci rℓ Mℓ cvy lx ly i k p q (T.ansPaths h) u v g)

include hN hF hk hT in
/-- **The decoded value of a decoding test** at a completion whose further identities hold
(Section 44): at every reading `M` of a map between the words of its tested space, it is the value of the decoding
(`decVal`) at a column, end and inner indices with equal irreducible strings, two summands and a map of the realized
category between their words. -/
theorem decodeF_decTest
    (hb : RowsEnc.BasisOK (s := s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex) (A := AA) bas)
    {pre₀ : List DSlot} {rℓ : ℕ} {Mℓ : FM} {cv : ℕ → FM} {cols : List (ℕ × List ℕ)} {yw : List ℕ}
    (hpre : pre = pre₀ ++ T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw) {lay : Cols.ColsLayout}
    (hcols : lay.2.1 = cols) (hyw : lay.toRows.2.2.1 = yw) (hbas : lay.1.2.2.2.1 = bas)
    (hcw : ∀ y ∈ cols, ∀ c ∈ y.2, ∃ x, carrierCode G R D z x = c) (hcy : ∀ c ∈ yw, ∃ x, carrierCode G R D z x = c)
    (hℓr : (SS).rows lay.1.2.1 = rℓ) (hℓc : (SS).cols lay.1.2.1 = (FC).osz (WR (rnest (carrierWord G R D z yw))))
    (hℓm : (SS).mat (AA) lay.1.2.1 = Mℓ)
    (hcol : ∀ y ∈ cols, (SS).rows y.1 = (FC).osz (WR (rnest (carrierWord G R D z y.2))) ∧ (SS).cols y.1 = 1 ∧
      (SS).mat (AA) y.1 = cv y.1)
    (hexd : ∀ e ∈ decIds (SS) (AA) (GP) lay (s₀.mats.length + pre₀.length)
      (T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw).length, e ∈ ex)
    (hEx : (SS).Extra (AA)) {pairs : List ((ℕ × ℕ) × (ℕ × ℕ))} {t : TestSpec}
    (ht : t ∈ decTests (SS) (GP) lay pairs) {M : FM}
    (hM : CornerRd G R D hz ((SS).rl ((SS).odec t.1.1.1) ++ (SS).sl ((SS).canonS t.1.1.2))
      ((SS).rl ((SS).odec t.1.2.1) ++ (SS).sl ((SS).canonS t.1.2.2)) M) :
    ∃ y ∈ cols, ∃ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (carrierWord G R D z y.2))).length - 1 ∧
      q.length = (Cut.flatW (rnest (carrierWord G R D z yw))).length - 1 ∧
      ∃ (h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z y.2))) i k p).map hci.ιc))).map
          (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z yw))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2)
      (u : (T.ansSrc (T.ansPaths h)).ι) (v : (T.ansTgt (T.ansPaths h)).ι)
      (g : real (gl R D) ((T.ansSrc (T.ansPaths h)).P u) ⟶ real (gl R D) ((T.ansTgt (T.ansPaths h)).P v)),
      (SS).decodeF (AA) t M = T.decVal hz hci rℓ Mℓ (cv y.1) (carrierWord G R D z y.2) (carrierWord G R D z yw)
        i k p q (T.ansPaths h) u v g := by
  unfold decTests at ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
  obtain ⟨hsL, hsR⟩ := T.decSlots_some hz sc hN ex ms hF hk hT hci hb₀ hb hpre hcols hyw hbas hcw hcy hℓr hℓc hℓm
    hcol hexd e he
  obtain ⟨kL, hkL⟩ := Option.isSome_iff_exists.1 hsL
  obtain ⟨kR, hkR⟩ := Option.isSome_iff_exists.1 hsR
  have hO := T.nO_gpart hz sc s₀ hN ex ms (by rw [hF.dims])
  have hnb : (GP).brg.length = T.nI := T.length_brg_gpartOf hz F.k N₀ ms
  have hlc : ∀ x, carrierCode G R D z x ≠ 0 := by
    rintro (b | e)
    · simp [carrierCode]
    · exact e.elim
  have hcc : ∀ x, carrierCode G R D z x ≤ nO (SS) (GP) := by
    rintro (b | e)
    · rw [hO]
      have h1 := hT.two
      have h2 := Bool.toNat_le b
      simp only [carrierCode]
      omega
    · exact e.elim
  have he₁ := he
  unfold decEntsLay at he₁
  rw [hcols] at he₁
  obtain ⟨y, hy, he₁⟩ := List.mem_flatMap.1 he₁
  have hla : gclO (SS) (GP) y.2 = (carrierWord G R D z y.2).map (optCode (carrierCode G R D z)) := by
    rw [carrierWord_codes (hcw y hy)]
    exact gclO_olc fun c hc => by obtain ⟨x, rfl⟩ := hcw y hy c hc; exact hcc x
  have hlY : gclO (SS) (GP) lay.toRows.2.2.1 = (carrierWord G R D z yw).map (optCode (carrierCode G R D z)) := by
    rw [hyw, carrierWord_codes hcy]
    exact gclO_olc fun c hc => by obtain ⟨x, rfl⟩ := hcy c hc; exact hcc x
  simp only [decEnts, hla, hlY, hnb, fltC_codes hlc, List.length_map, List.mem_flatMap, List.mem_range] at he₁
  obtain ⟨i₀, hi, k₀, hk₀, p, hp, q, hq, he₁⟩ := he₁
  obtain ⟨pI, hpl, rfl⟩ := GradRd.exists_idxList T.eI hp
  obtain ⟨qI, hql, rfl⟩ := GradRd.exists_idxList T.eI hq
  rw [← T.eI_symm_val hi, ← T.eI_symm_val hk₀] at he₁
  generalize T.eI ⟨i₀, hi⟩ = i at he₁
  generalize T.eI ⟨k₀, hk₀⟩ = k at he₁
  obtain ⟨h, u, tu, hu, v, tv, hv, pb, hpb, qb, hqb, he_eq⟩ :=
    T.mem_decEntsAt hz sc hN ex ms hF hk hT hci _ _ i k pI qI hpl hql he₁
  rw [hbas] at hpb hqb
  obtain ⟨hrr, hrc, hrm⟩ := hcol y hy
  -- the values at the two decoding slots
  have hkL₂ := hkL
  have hkR₂ := hkR
  rw [he_eq] at hkL₂ hkR₂
  have hpL := T.pushes_decL hz sc hN ex ms hF hk hT hci hb₀ hb _ i k qI hql (T.ansPaths h) v hv hqb hℓr hℓc hℓm
  have hpR := T.pushes_decR hz sc hN ex ms hF hk hT hci hb₀ hb _ i k pI hpl (T.ansPaths h) u hu hpb hrr hrc hrm
  have hmL := mat_decSlot hEx hkL₂ hpL
  have hmR := mat_decSlot hEx hkR₂ hpR
  obtain ⟨rL, -, mL⟩ := hmL
  obtain ⟨-, cR, mR⟩ := hmR
  have hkL' : (decSlot (SS) e.2.2.1).getD 0 = kL := by rw [hkL]; rfl
  have hkR' : (decSlot (SS) e.2.2.2).getD 0 = kR := by rw [hkR]; rfl
  have hval := T.decodeF_eq_decVal hz sc ex hF hk hci hb₀ (lx := carrierWord G R D z y.2)
    (ly := carrierWord G R D z yw) h u v hpb hqb (rℓ := rℓ) (Mℓ := Mℓ) (cvy := cv y.1)
    (t := (e.1, ((decSlot (SS) e.2.2.2).getD 0, (decSlot (SS) e.2.2.1).getD 0), (e.2.1, pairs)))
    (by rw [he_eq]) (by rw [he_eq]) (by rw [hkL']; exact rL) (by rw [hkR']; exact cR) (by rw [hkL']; exact mL)
    (by rw [hkR']; exact mR) hM
  obtain ⟨g, hg⟩ := hval
  exact ⟨y, hy, i, k, pI, qI, hpl, hql, h, u, v, g, hg⟩

include hN hF hk hT in
/-- **The linear tests of the decoding hold at the readings** (Section 44 and Theorem 41.3): when every
value of the decoding at the columns of the layout lies in the span of the mixed replica readings of a family with
torsion ratios, at exponents detecting torsion, the decoding tests at the mixed pairs pass at the readings. -/
theorem repSem_decTests
    (hb : RowsEnc.BasisOK (s := s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex) (A := AA) bas)
    {pre₀ : List DSlot} {rℓ : ℕ} {Mℓ : FM} {cv : ℕ → FM} {cols : List (ℕ × List ℕ)} {yw : List ℕ}
    (hpre : pre = pre₀ ++ T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw) {lay : Cols.ColsLayout}
    (hcols : lay.2.1 = cols) (hyw : lay.toRows.2.2.1 = yw) (hbas : lay.1.2.2.2.1 = bas)
    (hcw : ∀ y ∈ cols, ∀ c ∈ y.2, ∃ x, carrierCode G R D z x = c) (hcy : ∀ c ∈ yw, ∃ x, carrierCode G R D z x = c)
    (hℓr : (SS).rows lay.1.2.1 = rℓ) (hℓc : (SS).cols lay.1.2.1 = (FC).osz (WR (rnest (carrierWord G R D z yw))))
    (hℓm : (SS).mat (AA) lay.1.2.1 = Mℓ)
    (hcol : ∀ y ∈ cols, (SS).rows y.1 = (FC).osz (WR (rnest (carrierWord G R D z y.2))) ∧ (SS).cols y.1 = 1 ∧
      (SS).mat (AA) y.1 = cv y.1)
    (hexd : ∀ e ∈ decIds (SS) (AA) (GP) lay (s₀.mats.length + pre₀.length)
      (T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw).length, e ∈ ex)
    (hEx : (SS).Extra (AA)) {N kq : ℕ} [NeZero kq] {lam : Fin (3 + 1) → ℕ} {Sx : Set (Fin kq × Fin kq → ℂ)}
    (hlam : Arithmetic.DetectsTorsion N lam) (hS : ∀ τ ∈ Sx, SymPlGH.HasTorsionRatios τ)
    (hnat : ∀ y ∈ cols, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (carrierWord G R D z y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (carrierWord G R D z yw))).length - 1 →
      ∀ (h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z y.2))) i k p).map hci.ιc))).map
          (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z yw))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2)
      (u : (T.ansSrc (T.ansPaths h)).ι) (v : (T.ansTgt (T.ansPaths h)).ι)
      (g : real (gl R D) ((T.ansSrc (T.ansPaths h)).P u) ⟶ real (gl R D) ((T.ansTgt (T.ansPaths h)).P v)),
      T.decVal hz hci rℓ Mℓ (cv y.1) (carrierWord G R D z y.2) (carrierWord G R D z yw) i k p q (T.ansPaths h) u v g ∈
        Submodule.span ℂ (Replica.mixedReads N lam (OrdPal.posRep (3 + 1) kq) Sx)) :
    RepSem G R D hz (SS) (AA) (decTests (SS) (GP) lay (mixedPairs kq 3)) := by
  intro t ht M hM w hw
  have hpairs : t.2.2.2 = mixedPairs kq 3 := by
    unfold decTests at ht
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht
    rfl
  rw [hpairs] at hw
  obtain ⟨y, hy, i, k, p, q, hp, hq, h, u, v, g, hval⟩ := T.decodeF_decTest hz sc hN ex ms hF hk hT hci hb₀ hb hpre
    hcols hyw hbas hcw hcy hℓr hℓc hℓm hcol hexd hEx ht hM
  obtain ⟨x, x', rfl⟩ := OrdPal.mixedPairs_posRep hw
  rw [hval]
  exact Replica.pass_of_mixedSpan hlam (OrdPal.posRep (3 + 1) kq) hS (hnat y hy i k p q hp hq h u v g) x x'

end GradTab

end Tests

end SymPlGH.Decision.Compile.Bal.OddCol
