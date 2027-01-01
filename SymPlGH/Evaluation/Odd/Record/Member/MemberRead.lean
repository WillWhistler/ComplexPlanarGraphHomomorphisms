module

public import SymPlGH.Evaluation.Odd.Record.ElemCombStep
public import SymPlGH.Evaluation.Odd.Record.Cap.CapReadout

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tables of an element read at the root of a comb

See Section 15.

At the root of the comb over a word, the table of the action of an element with coordinates `ζ` over the flagged
members of the word is the combination with the coefficients `ζ` of the tables at the keys of the flagged members, and
the table of the identity is the table at the first key after the static keys (`memberRead`, `memberRead_eq`); the
readout is a program (`memberReadProgram`). The cut member `D m D` is the cut of the product of the values
(`cornerCut_val`), and the cut is invisible on a corner family (`blocksOf_sAct_ocut`), so the readout of the
coordinates of the product gives the entry of the cut member (`memberReadP_cutMember`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

/-! ## Combinations of tables -/

section Lin

variable {K : Type} [CommRing K]

/-- Mapping `g` over `0, …, n-1` gives the list `List.ofFn` of `g` on `Fin n`. -/
theorem range_map_eq_ofFn {α : Type} (n : ℕ) (g : ℕ → α) : (List.range n).map g = List.ofFn fun i : Fin n => g i :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

/-- **The table of a combination of flagged members**: the entries `∑_i ζ_i T[s₀ + σ_i]` at the shape of `n` family
members and `c` line indices. -/
def memberTab (n c : ℕ) (T : Tab K) (s₀ : ℕ) (σ : List ℕ) (ζ : List K) : Blk K :=
  (List.range n).map fun j => (List.range c).map fun t => (List.range n).map fun j' => (List.range c).map fun t' =>
    ((List.range ζ.length).map fun i => ζ.getD i 0 * blkAt (T.getD (s₀ + σ.getD i 0) []) j t j' t').sum

/-- **The tables read for an element**: the table of the combination and the table of the identity. -/
def memberRead (n c : ℕ) (T : Tab K) (s₀ : ℕ) (σ : List ℕ) (ζ : List K) : Tab K :=
  [memberTab n c T s₀ σ ζ, T.getD s₀ []]

/-- When the table entries at the shifted positions encode blocks `B i`, the member table encodes
the combination `∑ ζ_i • B i`. -/
theorem memberTab_encBlk {n c : ℕ} (T : Tab K) (s₀ : ℕ) (σ : List ℕ) (ζ : List K) (B : ℕ → Blocks K c n)
    (hB : ∀ i < ζ.length, T.getD (s₀ + σ.getD i 0) [] = encBlk (B i)) :
    memberTab n c T s₀ σ ζ = encBlk (∑ i ∈ Finset.range ζ.length, ζ.getD i 0 • B i) := by
  unfold memberTab encBlk
  simp only [range_map_eq_ofFn]
  congr 1
  funext j
  congr 1
  funext t
  congr 1
  funext j'
  congr 1
  funext t'
  rw [List.sum_ofFn]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_range fun i => ζ.getD i 0 * B i j j' t t']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB i i.isLt, blkAt_encBlk _ _ _ _ _ j.isLt t.isLt j'.isLt t'.isLt]

end Lin

section Blocks

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- Taking blocks commutes with finite linear combinations. -/
theorem blocksOf_sum_smul {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (s : Finset ℕ) (ζ : ℕ → L.K) (X : ℕ → Matrix m m L.K) :
    blocksOf R f (∑ i ∈ s, ζ i • X i) = ∑ i ∈ s, ζ i • blocksOf R f (X i) := by
  funext j j' t t'
  simp only [blocksOf, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply]

end Blocks

/-! ## The tables of an element at the root of a comb -/

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

local notation "W" => V.memberOf Fam i₀

/-- **The tables of an element read at the node of a prefix** (Lemma 15.24, the restricted actions at the output): when
the value `v` of the prefix of length `k` satisfies the invariant of the comb and `y` has the coordinates `ζ` over the
flagged members of the prefix, the tables read from `v` are the tables of the corner family of the node at the action
of `y` and the identity, and the node carries the labels and the vector tables of that family. -/
theorem memberRead_eq {St : V.ElemStatic Fam i₀ C d} {a : ℕ → Fin V.pieces} {cl : ℕ → C}
    {Dn : ∀ k, (W).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → (W).St laws [b]} {k : ℕ}
    {v : NodeVal L.K × CombExt.CombE L.K} (hv : ElemInv St a cl Dn xs k v) (ζ : List L.K)
    (hζ : ζ.length = CChain.nAt v.2.2.2 k) (y : (W).St laws (pfx a k))
    (hy : y = ∑ c ∈ Finset.range (CChain.nAt v.2.2.2 k), ζ.getD c 0 •
      CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v.2.2.2 k c) :
    ∃ labs : List (List (ℕ × ℕ)), (∀ ℓ ∈ labs, ℓ.length = (pfx a k).length) ∧
      IsCornerFamily laws ((W).stateMat (pfx a k) (Dn k)) ((W).labelFamily (pfx a k) (Dn k) labs) ∧
      v.1.2.2 = labs ∧ v.1.2.1 = vTab R ((W).labelFamily (pfx a k) (Dn k) labs) (St.vops (pfx a k) (clsPfx cl a k)) ∧
      memberRead labs.length (Fintype.card R.Reg) v.1.1 v.2.1.1 v.2.2.1 ζ =
        semTab R ((W).labelFamily (pfx a k) (Dn k) labs) [(W).sAct (pfx a k) y, 1] := by
  obtain ⟨-, -, -, labs, Cs, n, hn, hℓ, hfam, hv1, hs, -, hσ, hflag⟩ := hv
  refine ⟨labs, hℓ, hfam, by rw [hv1], by rw [hv1], ?_⟩
  have hT : v.1.1 = semTabC R ((W).labelFamily (pfx a k) (Dn k) labs)
      (CombExt.nodeList ((St.ops (pfx a k) (clsPfx cl a k)).map (mkey R)) (Cs.map (mkey R))
        (fun a' k' g => hatKey R laws ((pfx a k).map V.base) (St.Pi (pfx a k) a' k' g))
        (fun (c : Fin n) a' k' g => mkey R ((W).sAct (pfx a k) (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs)
          ((W).elemOne a (fun j => (Dn j).1)) v.2.2.2 k c)) *
            hatKey R laws ((pfx a k).map V.base) (St.Pi (pfx a k) a' k' g)) []) := by
    rw [hv1]
  have hmem : memberTab labs.length (Fintype.card R.Reg) v.1.1 v.2.1.1 v.2.2.1 ζ =
      encBlk (blocksOf R ((W).labelFamily (pfx a k) (Dn k) labs) ((W).sAct (pfx a k) y)) := by
    rw [memberTab_encBlk _ _ _ _ (fun c => blocksOf R ((W).labelFamily (pfx a k) (Dn k) labs) ((W).sAct (pfx a k)
      (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v.2.2.2 k c)))
      fun i hi => hflag i (by rw [hn, ← hζ]; exact hi)]
    rw [hy, ← sActL_apply, map_sum]
    simp only [map_smul]
    rw [blocksOf_sum_smul, hζ]
    rfl
  have hid : v.1.1.getD v.2.1.1 [] = encBlk (blocksOf R ((W).labelFamily (pfx a k) (Dn k) labs) 1) := by
    have hlenS : ((St.ops (pfx a k) (clsPfx cl a k)).map (mkey R)).length = (St.ops (pfx a k) (clsPfx cl a k)).length :=
      List.length_map _
    rw [hT, hs, ← hlenS, semTabC_getD _ _ (by simp [CombExt.nodeList]), CombExt.getD_nodeList_one, blocksOfC_one]
  simp only [memberRead, semTab, List.map_cons, List.map_nil, hmem, hid]

end VerificationData

/-! ## The readout as a program -/

namespace CapRead

variable {dP : ℕ} (P : Presentation dP) (c : ℕ)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "K3" => listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))
local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)))
local notation "K5" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
  P.bitEncoding))))
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

/-- The encoding of a node value with its record and coordinates. -/
abbrev memberInBits : BitEncoding ((NodeVal P.K × CombExt.CombE P.K) × List P.K) :=
  prodBitEncoding (prodBitEncoding (nodeValBits P) (CombExt.combEBits P)) KL

/-- **The readout of an element at a node** as a program, with `c` line indices: from the value of the node with its
record and the coordinates `ζ`, the tables `memberRead`, the index `1` of the identity and the vector tables of the
node. -/
def memberReadProgram : Program ((NodeVal P.K × CombExt.CombE P.K) × List P.K) (ReadIn P.K) (memberInBits P)
    (readInBits P) :=
  let X := memberInBits P
  let vP : Program _ _ X (prodBitEncoding (nodeValBits P) (CombExt.combEBits P)) :=
    projectFirst (prodBitEncoding (nodeValBits P) (CombExt.combEBits P)) KL
  let ζP : Program _ (List P.K) X KL := projectSecond (prodBitEncoding (nodeValBits P) (CombExt.combEBits P)) KL
  let nvP : Program _ _ X (nodeValBits P) := (projectFirst (nodeValBits P) (CombExt.combEBits P)).comp vP
  let eP : Program _ _ X (CombExt.combEBits P) := (projectSecond (nodeValBits P) (CombExt.combEBits P)).comp vP
  let TP : Program _ (Tab P.K) X K5 := (projectFirst K5 (prodBitEncoding K4 labelsBits)).comp nvP
  let VTP : Program _ (VTab P.K) X K4 :=
    (projectFirst K4 labelsBits).comp ((projectSecond K5 (prodBitEncoding K4 labelsBits)).comp nvP)
  let labsP : Program _ _ X labelsBits :=
    (projectSecond K4 labelsBits).comp ((projectSecond K5 (prodBitEncoding K4 labelsBits)).comp nvP)
  let s₀P : Program _ ℕ X NB := (projectFirst NB (prodBitEncoding NB NB)).comp
    ((projectFirst (prodBitEncoding NB (prodBitEncoding NB NB)) _).comp eP)
  let σP : Program _ (List ℕ) X NL := (projectFirst NL _).comp
    ((projectSecond (prodBitEncoding NB (prodBitEncoding NB NB)) _).comp eP)
  -- contexts (j, X), (t, (j, X)), (j', (t, (j, X))), (t', (j', (t, (j, X)))), (i, (t', (j', (t, (j, X)))))
  let E1 := prodBitEncoding NB X
  let E2 := prodBitEncoding NB E1
  let E3 := prodBitEncoding NB E2
  let E4 := prodBitEncoding NB E3
  let E5 := prodBitEncoding NB E4
  let x1 : Program _ _ E1 X := projectSecond NB X
  let x2 : Program _ _ E2 E1 := projectSecond NB E1
  let x3 : Program _ _ E3 E2 := projectSecond NB E2
  let x4 : Program _ _ E4 E3 := projectSecond NB E3
  let x5 : Program _ _ E5 E4 := projectSecond NB E4
  let i5 : Program _ ℕ E5 NB := projectFirst NB E4
  let t'5 : Program _ ℕ E5 NB := (projectFirst NB E3).comp x5
  let j'5 : Program _ ℕ E5 NB := (projectFirst NB E2).comp (x4.comp x5)
  let t5 : Program _ ℕ E5 NB := (projectFirst NB E1).comp (x3.comp (x4.comp x5))
  let j5 : Program _ ℕ E5 NB := (projectFirst NB X).comp (x2.comp (x3.comp (x4.comp x5)))
  let X5 : Program _ _ E5 X := x1.comp (x2.comp (x3.comp (x4.comp x5)))
  let σi : Program _ ℕ E5 NB := (getAt NB 0).comp (i5.fanout (σP.comp X5))
  let tab5 : Program _ (Blk P.K) E5 K4 := (getAt K4 []).comp ((add.comp ((s₀P.comp X5).fanout σi)).fanout (TP.comp X5))
  let ent5 : Program _ P.K E5 KB := (blkAtProgram P).comp ((j5.fanout (t5.fanout (j'5.fanout t'5))).fanout tab5)
  let ζi : Program _ P.K E5 KB := (getAt KB 0).comp (i5.fanout (ζP.comp X5))
  let term5 : Program _ P.K E5 KB := P.multiplicationProgram.comp (ζi.fanout ent5)
  let sum4 : Program _ P.K E4 KB :=
    P.fieldListSum.comp (mapOver ((rangeLen KB).comp (ζP.comp (x1.comp (x2.comp (x3.comp x4))))) term5)
  let row3 : Program _ (List P.K) E3 KL := mapOver (constant E3 NL (List.range c)) sum4
  let row2 : Program _ (List (List P.K)) E2 KLL :=
    mapOver ((rangeLen (listBitEncoding (prodBitEncoding NB NB))).comp (labsP.comp (x1.comp x2))) row3
  let row1 : Program _ (List (List (List P.K))) E1 K3 := mapOver (constant E1 NL (List.range c)) row2
  let memP : Program _ (Blk P.K) X K4 := mapOver ((rangeLen (listBitEncoding (prodBitEncoding NB NB))).comp labsP) row1
  let idP : Program _ (Blk P.K) X K4 := (getAt K4 []).comp (s₀P.fanout TP)
  let tabsProgram : Program _ (Tab P.K) X K5 := (consFramedList K4).comp (memP.fanout ((singletonFramedList K4).comp idP))
  (tabsProgram.fanout (constant X NB 1)).fanout VTP

/-- Running `memberReadProgram` computes the member read table and passes the vertex table through. -/
theorem memberReadProgram_run (T : Tab P.K) (VT : VTab P.K) (labs : List (List (ℕ × ℕ))) (e : CombExt.CombE P.K)
    (ζ : List P.K) :
    (memberReadProgram P c).run (((T, VT, labs), e), ζ) =
      ((memberRead labs.length c T e.1.1 e.2.1 ζ, 1), VT) := by
  simp [memberReadProgram, memberRead, memberTab]

end CapRead

/-! ## The cut members -/

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The product of two states in the neutral algebra of a word** is the cut of the product of their values. -/
theorem wordProd_val (V : VerificationData R laws) {U : List (Fin V.pieces)} (p q : V.NMor [] U) :
    (V.wordProd p q).1 = ocut R V.comp (V.sMul U p.1 q.1) := by
  show ocomp laws (NMor.wordMul V U).1 _ = _
  rw [V.wordMul_cut U, ← ocut_ocomp]
  rfl

/-- The cut of the left factor of a product is the cut of the product. -/
theorem sMul_ocut_left (V : VerificationData R laws) (U : List (Fin V.pieces)) (x y : V.St laws U) :
    V.sMul U (ocut R V.comp x) y = ocut R V.comp (V.sMul U x y) := by
  have hb := V.obimod_neutral (V.wordMul0_mem U)
  unfold sMul sTen
  rw [otensor_ocut_left laws V.comp_central, ← ocut_ocast, ocomp_ocut_right laws V.comp_central _ _ hb.1 hb.2.1]

/-- **The cut member `D m D`** is the cut of the product `D m D` of the values. -/
theorem cornerCut_val (V : VerificationData R laws) {U : List (Fin V.pieces)} (D m : V.NMor [] U) :
    (V.cornerCut D m).1 = ocut R V.comp (V.sMul U (V.sMul U D.1 m.1) D.1) := by
  rw [cornerCut, wordProd_val, wordProd_val, V.sMul_ocut_left U (V.sMul U D.1 m.1) D.1, V.ocut_comp_comp]

/-- **On a corner family of an actual state, the cut is invisible**: the tables of the action of `ocut e y` are those
of the action of `y`. -/
theorem blocksOf_sAct_ocut (V : VerificationData R laws) {U : List (Fin V.pieces)} (D : V.NMor [] U) {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hf : ∀ i, V.stateMat U D * f i = f i) (y : V.St laws U) :
    blocksOf R f (V.sAct U (ocut R V.comp y)) = blocksOf R f (V.sAct U y) := by
  have hcut : ∀ z : V.St laws U, V.sAct U (ocut R V.comp z) =
      (R.leftMul V.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)) *
        V.sAct U z := fun z => by
    rw [sAct, V.act_ocut V.comp_central, atUnit_ocut]
  have hE : R.adj (R.leftMul V.comp ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)) =
      R.leftMul V.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K) := by
    have hl : R.adj (R.leftMul V.comp) = R.leftMul V.comp := by
      have e : R.adj (R.leftMul V.comp) = R.leftMul (R.star V.comp) := R.adj_leftMul laws V.comp
      rw [e, V.star_comp]
    rw [R.adj_kronecker, hl, R.adj_one]
  have hD : (R.leftMul V.comp ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)) *
        V.stateMat U D = V.stateMat U D := by
    have hc : ocut R V.comp D.1 = D.1 := V.actual_cut _ _ _ D.2
    exact (hcut D.1).symm.trans (congrArg (V.sAct U) hc)
  have hfE : ∀ i, (R.leftMul V.comp ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)) * f i = f i :=
    fun i => by rw [← hf i, ← Matrix.mul_assoc, hD]
  rw [hcut]
  exact blocksOf_proj_mul f _ _ hE hfE

variable {V : VerificationData R laws}
variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

local notation "W" => V.memberOf Fam i₀

/-- **The entry of a cut member** (Section 15): at the node of a prefix satisfying the invariant of the
comb whose static vectors are the ambient vectors of a list of labels, when the product `D m D` of the corner
projection with a state `m` has the coordinates `ζ` over the flagged members, the readout of `ζ` is the table of the
corner family of the node at the action of the cut member `D m D` and the identity, the index of the identity, and the
vector tables of that family at the ambient vectors of the labels; the labels of the family are those of the value. -/
theorem memberReadP_cutMember {St : V.ElemStatic Fam i₀ C d} {a : ℕ → Fin V.pieces} {cl : ℕ → C}
    {Dn : ∀ k, (W).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → (W).St laws [b]} {k : ℕ}
    {v : NodeVal L.K × CombExt.CombE L.K} (hv : ElemInv St a cl Dn xs k v) (labsIn : List (List (ℕ × ℕ)))
    (hvops : St.vops (pfx a k) (clsPfx cl a k) = labsIn.map (ambVec laws ((pfx a k).map V.base)))
    (m : (W).NMor [] (pfx a k)) (ζ : List L.K) (hζ : ζ.length = CChain.nAt v.2.2.2 k)
    (hy : (W).sMul (pfx a k) ((W).sMul (pfx a k) (Dn k).1 m.1) (Dn k).1 =
      ∑ c ∈ Finset.range (CChain.nAt v.2.2.2 k), ζ.getD c 0 •
        CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v.2.2.2 k c) :
    ∃ labs : List (List (ℕ × ℕ)),
      IsCornerFamily laws ((W).stateMat (pfx a k) (Dn k)) ((W).labelFamily (pfx a k) (Dn k) labs) ∧
      v.1.2.2 = labs ∧
      (CapRead.memberReadProgram (recPres L) (Fintype.card R.Reg)).run (v, ζ) =
        ((semTab R ((W).labelFamily (pfx a k) (Dn k) labs)
            [atUnit (R.regAlgebra laws) (act laws V.pass (pfx a k) ((W).cornerCut (Dn k) m).1), 1], 1),
          vTab R ((W).labelFamily (pfx a k) (Dn k) labs) (labsIn.map (ambVec laws ((pfx a k).map V.base)))) := by
  obtain ⟨labs, -, hfam, hlabs, hVT, hread⟩ := memberRead_eq hv ζ hζ _ hy
  refine ⟨labs, hfam, hlabs, ?_⟩
  have hv' : v = ((v.1.1, v.1.2.1, v.1.2.2), v.2) := rfl
  rw [hv', CapRead.memberReadProgram_run, hlabs, hread, hVT, hvops]
  have hcut := (W).blocksOf_sAct_ocut (Dn k) ((W).labelFamily (pfx a k) (Dn k) labs) (fun i => (hfam.1 i).2)
    ((W).sMul (pfx a k) ((W).sMul (pfx a k) (Dn k).1 m.1) (Dn k).1)
  rw [← cornerCut_val] at hcut
  simp only [semTab, List.map_cons, List.map_nil]
  rw [← hcut]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
