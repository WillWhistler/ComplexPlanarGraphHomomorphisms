module

public import SymPlGH.Evaluation.Odd.Record.JoinLabels
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeDensity
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerSpan
public import SymPlGH.Evaluation.Odd.Record.StructuralMembers
public import SymPlGH.Evaluation.Odd.Record.RecordFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of a node from the corners of its halves at the transported member

Lemma 15.24 (for consecutive intervals `I`, `J`, `D_(I J) ≤ D_I ⊗ D_J` as
operators on the physical word too; the joined state lies inside the tensor product of the two child bases),
Theorem 15.20 (a state hangs at the support reached at its left end), Lemma 15.17.

At a member `i` of a family of verification components, the corner `D₁` of the left half `A` of a node `A ++ B` and
the corner `D₂` of the right half at the member `j` reached at the right end of `A` (`trm i A = some j`) juxtapose to a
state `y` of `A ++ B` at `i`, for `D₁` acting on the selected pieces of `A` (`juxt_corner_join`). The corner `D₂` is a
rational combination of structural states on the pieces of `B` (Lemma 15.24, `cornerFacts'`), so it is the cut by
`j` of one uncut neutral map `u`, whose cut by `i` is an actual state at `i` with the fibre of `D₂` when the pieces of
`B` are live at `i` too (`structComb_cut`, `omega_structComb_of_liveIn`); then
`y = D₁ ⊗ e_i u` reads as the average over the block group and, the cut readers of `A` at `i` being the readers cut on
the right by `j`, acts on chain composites as `𝔇₁ ⋆ 𝔇₂` (`act_cut_juxt`). So the corner of the node absorbs `y` and
the family of a node is the family of the concatenated labels of the selected candidates (`corner_chainOn_labels`):
`ambVec` of a concatenation of labels is the chain composite of the ambient vectors of the two parts
(`ambVec_append`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The chain composite with the identity on the left is the matrix itself. -/
theorem chainComp_one_left {w : List (Fin R.letters)} (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    R.chainComp (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K) X = X := by
  ext ⟨r, x⟩ ⟨q, ⟨⟩⟩
  change ∑ t, (1 : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) (r, ()) (t, ()) * X (t, x) (q, ()) = X (r, x) (q, ())
  simp [Matrix.one_apply]

/-- **The chain composite is associative** for a first factor on one letter. -/
theorem chainComp_single_assoc (a : Fin R.letters) {w w₂ : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × Unit) L.K)
    (Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (Z : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.chainComp X (R.chainComp Y Z) = R.chainComp (R.chainComp X Y) Z := by
  ext ⟨r, ⟨i, x⟩⟩ ⟨q, ⟨⟩⟩
  change ∑ t, X (r, (i, ())) (t, ()) * (∑ u, Y (t, (appendEquiv R.letterDim w w₂ x).1) (u, ()) *
      Z (u, (appendEquiv R.letterDim w w₂ x).2) (q, ())) =
    ∑ u, (∑ t, X (r, (i, ())) (t, ()) * Y (t, (appendEquiv R.letterDim w w₂ x).1) (u, ())) *
      Z (u, (appendEquiv R.letterDim w w₂ x).2) (q, ())
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable (laws) in
/-- **The ambient vector of a concatenation of labels** is the chain composite of the ambient vectors of the parts. -/
theorem ambVec_append : ∀ (w₁ : List (Fin R.letters)) (ps₁ : List (ℕ × ℕ)) (w₂ : List (Fin R.letters))
    (ps₂ : List (ℕ × ℕ)), ps₁.length = w₁.length →
      ambVec laws (w₁ ++ w₂) (ps₁ ++ ps₂) = R.chainComp (ambVec laws w₁ ps₁) (ambVec laws w₂ ps₂)
  | [], [], _, _, _ => (chainComp_one_left _).symm
  | a :: w, p :: ps, w₂, ps₂, h => by
    change R.chainComp (letterBasisVec laws a p) (ambVec laws (w ++ w₂) (ps ++ ps₂)) =
      R.chainComp (R.chainComp (letterBasisVec laws a p) (ambVec laws w ps)) (ambVec laws w₂ ps₂)
    rw [ambVec_append w ps w₂ ps₂ (by simpa using h)]
    exact chainComp_single_assoc a _ _ _
  | [], _ :: _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)

variable (laws) in
/-- **The ambient vectors are right-linear.** -/
theorem rightLinVec_ambVec : ∀ (w : List (Fin R.letters)) (ps : List (ℕ × ℕ)), R.RightLinVec laws (ambVec laws w ps)
  | [], _ => fun z => by
    change (1 : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) * _ = _ * (1 : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)
    rw [Matrix.one_mul, Matrix.mul_one]
    rfl
  | a :: w, p :: ps => RightLinVec.rightLinVec_chainComp laws (RightLinVec.rightLin_extend laws _ _)
      (rightLinVec_ambVec w ps)
  | _ :: _, [] => fun z => by simp [ambVec]

end RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- **The chain composite of the ambient vectors of the halves of a node** is the ambient vector of the concatenated
labels on the word of the node. -/
theorem chainOn_ambVec (A B : List (Fin V.pieces)) (ps₁ ps₂ : List (ℕ × ℕ)) (h : ps₁.length = A.length) :
    chainOn A B (ambVec laws (A.map V.base) ps₁) (ambVec laws (B.map V.base) ps₂) =
      ambVec laws ((A ++ B).map V.base) (ps₁ ++ ps₂) := by
  have key : ∀ {w w' : List (Fin R.letters)} (e : w = w') (ps : List (ℕ × ℕ)),
      (ambVec laws w' ps).submatrix
        (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) e))) id = ambVec laws w ps := by
    intro w w' e ps
    subst e
    ext p q
    rfl
  show (R.chainComp (ambVec laws (A.map V.base) ps₁) (ambVec laws (B.map V.base) ps₂)).submatrix
    (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) (V.mapAppend A B)))) id = _
  rw [← ambVec_append laws _ ps₁ _ ps₂ (by simpa using h)]
  exact key (V.mapAppend A B) _

end VerShared

namespace VerificationData

open VerShared (blockAverageOp chainOn classAverageOp clsL clsL_refines clsR clsR_refines heven_of_opCoords
  kron_classAverageOp opCoords permOp siteKron_opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## Readings at parities agreeing on the pieces of a word -/

section ParityCongr

variable {np : ℕ} {spin : Fin np → ℕ} {p q : Fin np → ℕ → ZMod 2}

/-- The parity of a coordinate of a word reads only the parities of the pieces of the word. -/
theorem wordParity_congr : ∀ {U : List (Fin np)}, (∀ a ∈ U, p a = q a) →
    ∀ y : Overlap.WordSiteIdx (pieceSites spin p) U,
      Overlap.wordParity (pieceSites spin p) y = Overlap.wordParity (pieceSites spin q) y
  | [], _, _ => rfl
  | a :: U, h, y => by
    show p a y.1.1.val + p a y.1.2.val + Overlap.wordParity (pieceSites spin p) y.2 =
      q a y.1.1.val + q a y.1.2.val + Overlap.wordParity (pieceSites spin q) y.2
    rw [h a List.mem_cons_self, wordParity_congr (fun b hb => h b (List.mem_cons_of_mem _ hb)) y.2]

/-- The Koszul exponent of a coordinate of a word reads only the parities of the pieces of the word. -/
theorem signExp_congr : ∀ {U : List (Fin np)}, (∀ a ∈ U, p a = q a) →
    ∀ y : Overlap.WordSiteIdx (pieceSites spin p) U,
      spinorDensity.signExp (parity := p) y = spinorDensity.signExp (spin := spin) (parity := q) y
  | [], _, _ => rfl
  | a :: U, h, y => by
    have hU : ∀ b ∈ U, p b = q b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    show p a y.1.2.val * Overlap.wordParity (pieceSites spin p) y.2 + spinorDensity.signExp (parity := p) y.2 =
      q a y.1.2.val * Overlap.wordParity (pieceSites spin q) y.2 + spinorDensity.signExp (parity := q) y.2
    rw [h a List.mem_cons_self, wordParity_congr hU y.2, signExp_congr hU y.2]

/-- The row indices of a coordinate of a word do not see the parities. -/
theorem rowOf_congr : ∀ {U : List (Fin np)} (y : Overlap.WordSiteIdx (pieceSites spin p) U),
    spinorDensity.rowOf (parity := p) y = spinorDensity.rowOf (spin := spin) (parity := q) y
  | [], _ => rfl
  | _ :: _, y => by
    show (y.1.1, spinorDensity.rowOf (parity := p) y.2) = (y.1.1, spinorDensity.rowOf (parity := q) y.2)
    rw [rowOf_congr y.2]

/-- The column indices of a coordinate of a word do not see the parities. -/
theorem colOf_congr : ∀ {U : List (Fin np)} (y : Overlap.WordSiteIdx (pieceSites spin p) U),
    spinorDensity.colOf (parity := p) y = spinorDensity.colOf (spin := spin) (parity := q) y
  | [], _ => rfl
  | _ :: _, y => by
    show (y.1.2, spinorDensity.colOf (parity := p) y.2) = (y.1.2, spinorDensity.colOf (parity := q) y.2)
    rw [colOf_congr y.2]

/-- The coordinates of a concatenation do not see the parities. -/
theorem siteAppendEquiv_congr : ∀ (u u' : List (Fin np)) (x : Overlap.WordSiteIdx (pieceSites spin p) (u ++ u')),
    Overlap.siteAppendEquiv (pieceSites spin p) u u' x = Overlap.siteAppendEquiv (pieceSites spin q) u u' x
  | [], _, _ => rfl
  | _ :: u, u', x => by
    show ((x.1, (Overlap.siteAppendEquiv (pieceSites spin p) u u' x.2).1),
        (Overlap.siteAppendEquiv (pieceSites spin p) u u' x.2).2) =
      ((x.1, (Overlap.siteAppendEquiv (pieceSites spin q) u u' x.2).1),
        (Overlap.siteAppendEquiv (pieceSites spin q) u u' x.2).2)
    rw [siteAppendEquiv_congr u u' x.2]

/-- The tensor product of two tensors does not see the parities. -/
theorem siteKron_congr {X Y X' Y' : List (Fin np)} (f : SiteMatrix ℂ (pieceSites spin p) X Y)
    (g : SiteMatrix ℂ (pieceSites spin p) X' Y') :
    siteKron (S := pieceSites spin q) f g = siteKron (S := pieceSites spin p) f g := by
  ext y x
  simp only [siteKron, Matrix.submatrix_apply, siteAppendEquiv_congr (p := q) (q := p)]

end ParityCongr

section WithParity

variable (S : VerLetters R laws) {p q : Fin S.pieces → ℕ → ZMod 2}

/-- **The coordinates of an operator** read only the parities of the pieces of its word. -/
theorem opCoords_withParity (U : List (Fin S.pieces)) (h : ∀ a ∈ U, p a = q a)
    (X : Matrix (WordIdx S.spin U) (WordIdx S.spin U) ℂ) :
    opCoords (V := (S.withParity p).toShared) U X = opCoords (V := (S.withParity q).toShared) U X := by
  ext y u
  show Overlap.sgn ℂ (spinorDensity.signExp (parity := p) y) * _ =
    Overlap.sgn ℂ (spinorDensity.signExp (parity := q) y) * _
  rw [signExp_congr h y, rowOf_congr (q := q) y, colOf_congr (q := q) y]

/-- The word function does not depend on the parity attached to the datum. -/
theorem wordFunTo_withParity : ∀ (U : List (Fin S.pieces)) (s : WordIdx S.spin U),
    (S.withParity p).wordFunTo U s = (S.withParity q).wordFunTo U s
  | [], _ => funext fun k => k.elim0
  | _ :: U, s => by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    exact congrFun (wordFunTo_withParity U s.2) j

/-- **The graded place permutations** read only the parities of the pieces of the word. -/
theorem permOp_withParity (U : List (Fin S.pieces)) (h : ∀ a ∈ U, p a = q a) (σ : Equiv.Perm (Fin U.length)) :
    (S.withParity p).permOp U σ = (S.withParity q).permOp U σ := by
  have hk : ∀ k : Fin U.length, p (U.get k) = q (U.get k) := fun k => h _ (List.get_mem U k)
  unfold VerShared.permOp
  split_ifs with hU
  · ext y x
    simp only [Matrix.submatrix_apply, permMat, Matrix.of_apply, koszulExp, VerShared.spinDeg, hk,
      VerShared.wordFun, Equiv.coe_fn_mk, wordFunTo_withParity S (p := p) (q := q) U]
  · rfl

/-- **The class averages** read only the parities of the pieces of the word. -/
theorem classAverageOp_withParity (U : List (Fin S.pieces)) (h : ∀ a ∈ U, p a = q a) {C : Type} [DecidableEq C]
    (cls : Fin U.length → C) :
    (S.withParity p).classAverageOp U cls = (S.withParity q).classAverageOp U cls := by
  unfold VerShared.classAverageOp
  exact congrArg _ (Finset.sum_congr rfl fun σ _ => permOp_withParity S U h σ)

/-- **The corner of a word read at two parities agreeing on its pieces** is the same operator in coordinates. -/
theorem opCoords_classAverageOp_withParity (U : List (Fin S.pieces)) (h : ∀ a ∈ U, p a = q a) {C : Type}
    [DecidableEq C] (cls : Fin U.length → C) :
    opCoords (V := (S.withParity p).toShared) U ((S.withParity p).classAverageOp U cls) =
      opCoords (V := (S.withParity q).toShared) U ((S.withParity q).classAverageOp U cls) := by
  rw [classAverageOp_withParity S U h cls]
  exact opCoords_withParity S U h _

/-- A structural diagram at one parity of the pieces, read at another. -/
def structRepar : ∀ {U W : List (Fin S.pieces)},
    VDiag (S.withParity p).structGens U W → VDiag (S.withParity q).structGens U W
  | _, _, .id U => VDiag.id (G := (S.withParity q).structGens) U
  | _, _, .mul a => VDiag.mul (G := (S.withParity q).structGens) a
  | _, _, .unit a => VDiag.unit (G := (S.withParity q).structGens) a
  | _, _, .symm a c => VDiag.symm (G := (S.withParity q).structGens) a c
  | _, _, .gen k => k.elim
  | _, _, .comp g f => .comp (structRepar g) (structRepar f)
  | _, _, .tensor f g => .tensor (structRepar f) (structRepar g)
  | _, _, .adj f => .adj (structRepar f)

variable {S}

/-- The physical reading of a structural diagram does not see the parities. -/
theorem phys_structRepar (z : R.Reg → L.K) : ∀ {U W : List (Fin S.pieces)}
    (d : VDiag (S.withParity p).structGens U W), (structRepar S (q := q) d).phys laws z = d.phys laws z
  | _, _, .id _ => rfl
  | _, _, .mul _ => rfl
  | _, _, .unit _ => rfl
  | _, _, .symm _ _ => rfl
  | _, _, .gen k => k.elim
  | _, _, .comp g f => by
    show ocomp laws _ _ = ocomp laws _ _
    rw [phys_structRepar z g, phys_structRepar z f]
  | _, _, .tensor f g => by
    show ocast R _ _ (otensor laws _ _) = ocast R _ _ (otensor laws _ _)
    rw [phys_structRepar z f, phys_structRepar z g]
  | _, _, .adj f => by
    show oadj laws _ = oadj laws _
    rw [phys_structRepar z f]

/-- A structural diagram on a set of pieces is on that set at every parity. -/
theorem liveIn_structRepar {P : Fin S.pieces → Prop} : ∀ {U W : List (Fin S.pieces)}
    (d : VDiag (S.withParity p).structGens U W), d.LiveIn P → (structRepar S (q := q) d).LiveIn P
  | _, _, .id _, h => h
  | _, _, .mul _, h => h
  | _, _, .unit _, h => h
  | _, _, .symm _ _, h => h
  | _, _, .gen k, _ => k.elim
  | _, _, .comp g f, h => ⟨liveIn_structRepar g h.1, liveIn_structRepar f h.2⟩
  | _, _, .tensor f g, h => ⟨liveIn_structRepar f h.1, liveIn_structRepar g h.2⟩
  | _, _, .adj f, h => liveIn_structRepar f h

/-- **The fibre reading of a structural diagram** reads only the parities of its pieces. -/
theorem omega_structRepar {P : Fin S.pieces → Prop} (h : ∀ a, P a → p a = q a) :
    ∀ {U W : List (Fin S.pieces)} (d : VDiag (S.withParity p).structGens U W), d.LiveIn P →
      (structRepar S (q := q) d).omega = d.omega
  | _, _, .id _, _ => rfl
  | _, _, .mul _, _ => rfl
  | _, _, .unit _, _ => rfl
  | _, _, .symm a c, hl => by
    ext y x
    show (if y.1 = x.2.1 ∧ y.2.1 = x.1 then Overlap.sgn ℂ ((q a x.1.1.val + q a x.1.2.val) *
        (q c x.2.1.1.val + q c x.2.1.2.val)) else 0) =
      if y.1 = x.2.1 ∧ y.2.1 = x.1 then Overlap.sgn ℂ ((p a x.1.1.val + p a x.1.2.val) *
        (p c x.2.1.1.val + p c x.2.1.2.val)) else 0
    rw [h a hl.1, h c hl.2]
  | _, _, .gen k, _ => k.elim
  | _, _, .comp g f, hl => by
    simp only [structRepar, VDiag.omega, omega_structRepar h g hl.1, omega_structRepar h f hl.2]
  | _, _, .tensor f g, hl => by
    simp only [structRepar, VDiag.omega, omega_structRepar h f hl.1, omega_structRepar h g hl.2]
    exact siteKron_congr _ _
  | _, _, .adj f, hl => by
    simp only [structRepar, VDiag.omega, omega_structRepar h f hl]
    rfl

end WithParity

/-! ## The fibre operators at the members of a family -/

/-- The word function at a member of a family is the word function of the data. -/
theorem wordFunTo_memberOf (Fam : VerFamily V.toLetters) (i : Fam.ι) :
    ∀ (U : List (Fin V.pieces)) (s : WordIdx V.spin U), (V.memberOf Fam i).wordFunTo U s = V.wordFunTo U s
  | [], _ => funext fun k => k.elim0
  | _ :: U, s => by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    exact congrFun (wordFunTo_memberOf Fam i U s.2) j

/-- **The juxtaposed corners of the halves of a node** (Section 15): at the member `i`,
for the corner `D₁` of `A` acting on the selected pieces of `A` and the corner `D₂` of `B` at the member `j` reached at
the right end of `A`, the pieces of `B` being live at `i`, a state of `A ++ B` at `i` reads as the average over the
block group and acts on chain composites as `𝔇₁ ⋆ 𝔇₂`. -/
theorem juxt_corner_join (Fam : VerFamily V.toLetters) (hcp : Fam.ClassParity) (i j : Fam.ι)
    (A B : List (Fin V.pieces))
    (htr : Fam.trm i A = some j) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin (A ++ B).length → C)
    (hcls : ∀ a b, cls a = cls b → (A ++ B).get a = (A ++ B).get b)
    (D₁ : (V.memberOf Fam i).NMor [] A)
    (hD₁ : D₁.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A (clsL A B cls)))
    (hJ : ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D₁.1) = act laws V.pass A D₁.1)
    (D₂ : (V.memberOf Fam j).NMor [] B)
    (hD₂ : D₂.ω = opCoords (V := (V.memberOf Fam j).toShared) B ((V.memberOf Fam j).classAverageOp B (clsR A B cls)))
    (hB : (V.memberOf Fam i).LiveWord B) :
    ∃ y : (V.memberOf Fam i).NMor [] (A ++ B),
      y.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ B)
        (blockAverageOp (V := (V.memberOf Fam i).toShared) A B cls) ∧
      ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
        (V.memberOf Fam i).stateMat (A ++ B) y * chainOn A B X₁ X₂ =
          chainOn A B ((V.memberOf Fam i).stateMat A D₁ * X₁) ((V.memberOf Fam j).stateMat B D₂ * X₂) := by
  have hBj : (V.memberOf Fam j).LiveWord B := liveWord_of_corner (clsR_refines A B cls hcls) hD₂
  have hA : (V.memberOf Fam i).LiveWord A := liveWord_of_corner (clsL_refines A B cls hcls) hD₁
  have hBp : ∀ a ∈ B, Fam.par j a = Fam.par i a := fun a ha => hcp.par_trm htr hA a (hB a ha) (hBj a ha)
  -- the corner of `B` at `j` is a rational combination of structural diagrams on the pieces of `B` read at `j`
  obtain ⟨D', hD'ω, ps, q, hs, hD'⟩ :=
    cornerFacts' (V.memberOf Fam j) B C (clsR A B cls) (clsR_refines A B cls hcls) hBj
  have hD₂D' : D₂ = D' := NMor.ω_injective (hD₂.trans hD'ω.symm)
  obtain ⟨l, hlP, hl⟩ := (V.memberOf Fam j).exists_structComb_in ps q hs
  have hD₂val : D₂.1 = structComb (V := V.memberOf Fam j) l (Fam.F j).comp := by
    rewrite [hD₂D', hD', hl]
    rfl
  have hD₂cut : D₂.1 = ocut R (Fam.F j).comp (structComb (V := V.memberOf Fam j) l R.unit) := by
    rw [hD₂val]
    exact structComb_cut (V := V.memberOf Fam j) (Fam.F j) l
  -- the same diagrams read at `i`, whose parities agree with those at `j` on the pieces of `B`
  let l' := l.map fun dq => (structRepar V.toLetters (q := Fam.par i) dq.1, dq.2)
  have hcomb : ∀ z, structComb (V := V.memberOf Fam i) l' z = structComb (V := V.memberOf Fam j) l z := by
    intro z
    simp only [structComb, l', List.map_map, Function.comp_def, phys_structRepar]
  have hl'P : ∀ dq ∈ l', dq.1.LiveIn fun p : Fin V.pieces => p ∈ B := by
    intro dq hdq
    obtain ⟨dq₀, h₀, rfl⟩ := List.mem_map.1 hdq
    exact liveIn_structRepar _ (hlP dq₀ h₀)
  let xB : (V.memberOf Fam i).NMor [] B :=
    ⟨structComb (V := V.memberOf Fam i) l' (Fam.F i).comp, structComb_mem (V := V.memberOf Fam i) (Fam.F i) l'⟩
  have hxBω : xB.ω = D₂.ω := by
    show (Fam.F i).omega [] B (cplx (structComb (V := V.memberOf Fam i) l' (Fam.F i).comp)) =
      (Fam.F j).omega [] B (cplx D₂.1)
    rw [hD₂val, omega_structComb_of_liveIn (V := V.memberOf Fam i) (Fam.F i) l'
        fun dq hdq => VDiag.LiveIn.mono (fun p hp => hB p hp) (hl'P dq hdq),
      omega_structComb_of_liveIn (V := V.memberOf Fam j) (Fam.F j) l
        fun dq hdq => VDiag.LiveIn.mono (fun p hp => hBj p hp) (hlP dq hdq)]
    simp only [l', List.map_map, Function.comp_def]
    refine congrArg List.sum (List.map_congr_left fun dq hdq => ?_)
    rw [omega_structRepar (P := fun p : Fin V.pieces => p ∈ B) (fun a ha => hBp a ha) dq.1 (hlP dq hdq)]
  have hc : opCoords (V := (V.memberOf Fam j).toShared) B ((V.memberOf Fam j).classAverageOp B (clsR A B cls)) =
      opCoords (V := (V.memberOf Fam i).toShared) B ((V.memberOf Fam i).classAverageOp B (clsR A B cls)) :=
    opCoords_classAverageOp_withParity V.toLetters B hBp _
  have hxBi : xB.ω = opCoords (V := (V.memberOf Fam i).toShared) B
      ((V.memberOf Fam i).classAverageOp B (clsR A B cls)) := hxBω.trans (hD₂.trans hc)
  have hxB : structComb (V := V.memberOf Fam i) l' (Fam.F i).comp =
      ocut R (Fam.F i).comp (structComb (V := V.memberOf Fam j) l R.unit) := by
    rw [structComb_cut (V := V.memberOf Fam i) (Fam.F i) l', hcomb]
  have hun : structComb (V := V.memberOf Fam j) l R.unit ∈ V.neutral [] B :=
    (V.memberOf Fam j).structComb_unit_neutral l
  generalize structComb (V := V.memberOf Fam j) l R.unit = u at hD₂cut hxB hun
  refine ⟨D₁.tensor xB, ?_, fun X₁ X₂ h₁ _ => ?_⟩
  · rw [NMor.ω_tensor, hxBi, hD₁]
    have hev2 : SiteEven (opCoords (V := (V.memberOf Fam i).toShared) B
        ((V.memberOf Fam i).classAverageOp B (clsR A B cls))) :=
      hxBi ▸ (V.memberOf Fam i).siteEven_nmorω xB
    have hev := heven_of_opCoords (V := (V.memberOf Fam i).toShared) B
      ((V.memberOf Fam i).classAverageOp B (clsR A B cls)) hev2
    have e1 := siteKron_opCoords (V := (V.memberOf Fam i).toShared) A B
      ((V.memberOf Fam i).classAverageOp A (clsL A B cls)) ((V.memberOf Fam i).classAverageOp B (clsR A B cls)) hev
    erw [kron_classAverageOp (V := (V.memberOf Fam i).toShared) A B cls hcls] at e1
    exact e1
  · have hD₁cut : ocut R (Fam.F i).comp D₁.1 = D₁.1 := (Fam.F i).actual_cut _ _ _ D₁.2
    have hD₁c : compress laws V.proj D₁.1 = D₁.1 := (Fam.F i).actual_proj _ _ _ D₁.2
    have hD₁b : R.OBimod laws D₁.1 := (V.memberOf Fam i).obimod_actual D₁.2
    -- the juxtaposition is the cut by `i` of `D₁ ⊗ u`
    have hy : (D₁.tensor xB).1 = ocut R (Fam.F i).comp (ocast R rfl (jflat_append V.base A B).symm
        (otensor laws (u := []) (v := R.jflat V.base A) (u' := []) (v' := R.jflat V.base B) D₁.1 u)) := by
      have e0 : (D₁.tensor xB).1 = ocast R (jflat_append V.base [] []).symm (jflat_append V.base A B).symm
          (otensor laws (u := []) (v := R.jflat V.base A) (u' := []) (v' := R.jflat V.base B) D₁.1
            (structComb (V := V.memberOf Fam i) l' (Fam.F i).comp)) := rfl
      have e3 : otensor laws (u := []) (v := R.jflat V.base A) (u' := []) (v' := R.jflat V.base B) D₁.1
          (ocut R (Fam.F i).comp u) = ocut R (Fam.F i).comp (otensor laws D₁.1 u) :=
        (V.memberOf Fam i).otensor_ocut_compressed D₁.1 u hD₁c hD₁b
      have hcast : ∀ {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v),
          ocast R hu hv (ocut R (Fam.F i).comp f) = ocut R (Fam.F i).comp (ocast R hu hv f) := by
        intro u u' v v' hu hv f
        subst hu hv
        rfl
      rewrite [e0, hxB]
      exact (congrArg (ocast R (jflat_append V.base [] []).symm (jflat_append V.base A B).symm) e3).trans
        (hcast _ _ _)
    -- its action: the readers of `A` carry the cut by `i` to the cut by `j`
    have e1 : act laws V.pass A (ocut R (Fam.F i).comp D₁.1) = act laws V.pass A D₁.1 :=
      congrArg (act laws V.pass A) hD₁cut
    have e2 : act laws V.pass B (ocut R (Fam.F j).comp u) = act laws V.pass B D₂.1 :=
      congrArg (act laws V.pass B) hD₂cut.symm
    have hP : ocomp laws (pieceProj laws V.reader (Fam.F i).comp A)
        (act laws V.pass A (ocut R (Fam.F i).comp D₁.1)) = act laws V.pass A (ocut R (Fam.F i).comp D₁.1) :=
      (congrArg (ocomp laws (pieceProj laws V.reader (Fam.F i).comp A)) e1).trans (hJ.trans e1.symm)
    have hact := V.act_cut_juxt (Fam.F i).comp_central (Fam.F j).comp_central (Fam.F j).comp_idem A B
      (Fam.trm_some i A j htr) D₁.1 hD₁b u hun hP
    rw [e1, e2] at hact
    change atUnit (R.regAlgebra laws) (act laws V.pass (A ++ B) (D₁.tensor xB).1) * chainOn A B X₁ X₂ = _
    have h : HEq (act laws V.pass (A ++ B) (D₁.tensor xB).1)
        (otensor laws (act laws V.pass A D₁.1) (act laws V.pass B D₂.1)) := by
      rw [hy, hact]
      exact heq_ocast _ _ _
    rw [atUnit_heq (V.mapAppend A B) (V.mapAppend A B) h, Matrix.submatrix_mul_equiv,
      atUnit_otensor_chainComp _ _ ((V.memberOf Fam i).obimod_act A D₁.2)
        ((V.memberOf Fam j).obimod_act B D₂.2) X₁ X₂ h₁]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
