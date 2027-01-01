module

public import SymPlGH.Paper.Section14DiscValues
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Evaluation.Odd.Record.LiftedStripNestRows

/-!
# Rule 1: a local tensor (Lemma 14.50)

The value of a disc at a station (Section 14.10, 'The value of a disc') in the fixed unit vectors of the simple
bimodules of its front is the probe row of its value `discVal` at the summand `c` on the right (`stationRow`), a vector
in a space that depends on the port, the stations and the numbers only.

A construction (C1) composes the local tensor in its port `Λ'` with an arrangement of the discs `Δ₁, …, Δₘ` and of the
legs of `Λ'` in the front (`C1Front`). The tensor products of the arrangement are read at the stations found from the
right by the matchings of the numbered fronts and legs (`c1Vals`), and the arrangement gives a multilinear map of the
values of its discs (`c1Map`, `mrow_c1Front`).

* `rule1`: **Rule 1** (Lemma 14.50): `val_Δ(z, c) = Λ_𝐥(val_{Δ₁}(z, c_{Δ₁}), …, val_{Δₘ}(z, c_{Δₘ}))`,
  `Λ_𝐥 = rule1Map`;
* `c1Map_tensor_none`: `Λ_𝐥` is zero where a front to the right has no summand at the station;
* `stationRow_eq_zero_of_not_consistent`: the value is zero where the lists do not compose.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker TensorProduct

/-! ## The steps on the values at the stations as linear maps -/

section Steps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}

/-- The composite step on the values at a station, `G ↦ compP v A G`, a linear map. -/
def compPL (v : List (Fin R.letters)) (A' : M.LMat) : M.PRow →ₗ[L.K] M.PRow where
  toFun G := M.compP v A' G
  map_add' G G' := by
    funext p o q
    simp only [MoritaLines.compP, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' z G := by
    funext p o q
    simp only [MoritaLines.compP, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem compPL_apply (v : List (Fin R.letters)) (A' : M.LMat) (G : M.PRow) : compPL v A' G = M.compP v A' G := rfl

variable (hsize : ∀ b, 0 < M.size b)

/-- The tensor step on the values at the stations, a bilinear map. -/
def tensPB (u₁ u₂ : List (Fin R.letters)) (c₁ : Fin M.blocks) : M.PRow →ₗ[L.K] M.PRow →ₗ[L.K] M.PRow :=
  LinearMap.mk₂ L.K (M.tensP hsize u₁ u₂ c₁)
    (fun X X' Y => by
      funext p o q
      simp only [MoritaLines.tensP, Pi.add_apply]
      split_ifs
      · simp only [add_mul, Finset.sum_add_distrib]
      · simp)
    (fun z X Y => by
      funext p o q
      simp only [MoritaLines.tensP, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · simp only [Finset.mul_sum, mul_assoc]
      · simp)
    (fun X Y Y' => by
      funext p o q
      simp only [MoritaLines.tensP, Pi.add_apply]
      split_ifs
      · simp only [mul_add, Finset.sum_add_distrib]
      · simp)
    (fun z X Y => by
      funext p o q
      simp only [MoritaLines.tensP, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp)

theorem tensPB_apply (u₁ u₂ : List (Fin R.letters)) (c₁ : Fin M.blocks) (X Y : M.PRow) :
    tensPB hsize u₁ u₂ c₁ X Y = M.tensP hsize u₁ u₂ c₁ X Y := rfl

end Steps

/-! ## The arrangement of a construction (C1) -/

section Front

variable {n : ℕ} (S : CouponSignature n)

/-- **The arrangement of a construction (C1)** after its local tensor: the discs `Δⱼ` (holes, with their ports and
fronts) and the legs of the local tensor that lie in the front, side by side. -/
inductive C1Front : List (Fin n) → List (Fin n) → Type
  | disc (u v : List (Fin n)) : C1Front u v
  | leg {u v : List (Fin n)} (E : Expr S u v) : C1Front u v
  | tensor {u v u' v' : List (Fin n)} : C1Front u v → C1Front u' v' → C1Front (u ++ u') (v ++ v')

variable {S}

namespace C1Front

/-- The number of discs of an arrangement. -/
def holes : {u v : List (Fin n)} → C1Front S u v → ℕ
  | _, _, .disc _ _ => 1
  | _, _, .leg _ => 0
  | _, _, .tensor F₁ F₂ => F₁.holes + F₂.holes

variable (readers : Fin n → ℕ) (G : Type)

/-- **The local labels of an arrangement**: the list of every disc and of every tensor product, the labels of the
legs, and the numbers of the letters of the fronts and of the legs. -/
def Local : {u v : List (Fin n)} → C1Front S u v → Type
  | _, v, .disc _ _ => G × {tw : TSel readers // tw.letters = v}
  | _, v, .leg E => Expr.Labels G readers E × {tw : TSel readers // tw.letters = v}
  | _, _, .tensor F₁ F₂ => G × Local F₁ × Local F₂

/-- **The discs placed in an arrangement**: a term with its labels in every hole. -/
def Filling : {u v : List (Fin n)} → C1Front S u v → Type
  | u, v, .disc _ _ => Σ D : Expr S u v, Expr.Labels G readers D
  | _, _, .leg _ => Unit
  | _, _, .tensor F₁ F₂ => Filling F₁ × Filling F₂

variable {readers G}

/-- The term of an arrangement with its discs: `T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ}` with the legs between them. -/
def expr : {u v : List (Fin n)} → (F : C1Front S u v) → F.Filling readers G → Expr S u v
  | _, _, .disc _ _, x => x.1
  | _, _, .leg E, _ => E
  | _, _, .tensor F₁ F₂, x => .tensor (F₁.expr x.1) (F₂.expr x.2)

/-- The labels of the term of an arrangement. -/
def labels : {u v : List (Fin n)} → (F : C1Front S u v) → F.Local readers G → (x : F.Filling readers G) →
    Expr.Labels G readers (F.expr x)
  | _, _, .disc _ _, _, x => x.2
  | _, _, .leg _, lab, _ => lab.1
  | _, _, .tensor F₁ F₂, lab, x => (lab.1, F₁.labels lab.2.1 x.1, F₂.labels lab.2.2 x.2)

/-- The list at the top of an arrangement. -/
def topList : {u v : List (Fin n)} → (F : C1Front S u v) → F.Local readers G → G
  | _, _, .disc _ _, lab => lab.1
  | _, _, .leg E, lab => Expr.top E lab.1
  | _, _, .tensor _ _, lab => lab.1

/-- The discs carry the lists of the local labels at their tops. -/
def FillTops : {u v : List (Fin n)} → (F : C1Front S u v) → F.Local readers G → F.Filling readers G → Prop
  | _, _, .disc _ _, lab, x => Expr.top x.1 x.2 = lab.1
  | _, _, .leg _, _, _ => True
  | _, _, .tensor F₁ F₂, lab, x => FillTops F₁ lab.2.1 x.1 ∧ FillTops F₂ lab.2.2 x.2

theorem top_labels : ∀ {u v : List (Fin n)} (F : C1Front S u v) (lab : F.Local readers G) (x : F.Filling readers G),
    F.FillTops lab x → Expr.top (F.expr x) (F.labels lab x) = F.topList lab
  | _, _, .disc _ _, _, _, h => h
  | _, _, .leg _, _, _, _ => rfl
  | _, _, .tensor _ _, _, _, _ => rfl

/-- **The numbers of the letters of the front** of an arrangement: those of the fronts of its discs and of its legs. -/
def tsel : {u v : List (Fin n)} → (F : C1Front S u v) → F.Local readers G → TSel readers
  | _, _, .disc _ _, lab => lab.2.1
  | _, _, .leg _, lab => lab.2.1
  | _, _, .tensor F₁ F₂, lab => tsel F₁ lab.2.1 ++ tsel F₂ lab.2.2

theorem tsel_letters : ∀ {u v : List (Fin n)} (F : C1Front S u v) (lab : F.Local readers G),
    (F.tsel lab).letters = v
  | _, _, .disc _ _, lab => lab.2.2
  | _, _, .leg _, lab => lab.2.2
  | _, _, .tensor F₁ F₂, lab => by
      change (tsel F₁ lab.2.1 ++ tsel F₂ lab.2.2).letters = _
      rw [TSel.letters, List.map_append]
      exact congrArg₂ (· ++ ·) (tsel_letters F₁ lab.2.1) (tsel_letters F₂ lab.2.2)

end C1Front

end Front

/-! ## The value of a disc at a station, and the map of a construction (C1) -/

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

/-- **The value of a disc at a station** `val_Δ(z, ω)`, a vector of the space `𝓜` of the station: the coordinates
(the probe row) of the value of the term `D : u → v` at the right offset `ρ`, restricted to the summand `c` on the
right, into the numbered string of its front (the numbers `tw` of the letters of the front, which its runs carry
there), in the fixed unit vectors of the simple bimodules of the front. -/
def stationRow (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (μ : Expr.Labels R.Perms readers D)
    (tw : TSel readers) (hw : tw.letters = v) (c : Fin M.blocks) : M.PRow :=
  ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ D μ 1 1)
    (T.selWord readers hreaders tw (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tw _ hw) c

/-- **The map `Λ_𝐥` of an arrangement** at the right offset `ρ`, the input list `(h, s)` and the station `c`: the tensor
steps of the arrangement at the stations found from the right by the matchings of the fronts and legs, the legs read
at their local labels, each disc after the identity of its port at its input list. A multilinear map in the values of
the discs at their stations; zero where a front to the right has no line at the station. -/
def c1Map : (ρ : H) → (h : R.Perms) → (s : H) → (c : Fin M.blocks) → {u v : List (Fin n)} → (F : C1Front S u v) →
    F.Local readers R.Perms → MultilinearMap (RingHom.id L.K) (fun _ : Fin F.holes => M.PRow) M.PRow
  | ρ, h, s, _, _, _, .disc u _, _ =>
      show MultilinearMap (RingHom.id L.K) (fun _ : Fin 1 => M.PRow) M.PRow from
      MultilinearMap.ofSubsingleton (RingHom.id L.K) M.PRow M.PRow (0 : Fin 1)
        (compPL (T.word u (leftLift T.σ u ρ))
          (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ (Expr.id u) 1 h s)))
  | ρ, h, s, c, u, v, .leg E, lab =>
      show MultilinearMap (RingHom.id L.K) (fun _ : Fin 0 => M.PRow) M.PRow from
      MultilinearMap.constOfIsEmpty (RingHom.id L.K) _
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ E lab.1 h s)
          (T.selWord readers hreaders lab.2.1 (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders lab.2.1 _ lab.2.2)
          c)
  | ρ, h, s, c, _, _, .tensor (u := u) (u' := u') (v' := v') F₁ F₂, lab =>
      match M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c with
      | some c₁ =>
          (((tensPB hsize (T.word u (leftLift T.σ (u ++ u') ρ * s)) (T.word u' (leftLift T.σ u' ρ * s)) c₁).compr₂
              LinearMap.id |> TensorProduct.lift).compMultilinearMap
            ((c1Map (leftLift T.σ v' ρ) (F₂.topList lab.2.2 * act (nodeTwist T.σ u' v' ρ) h)
                (nodeTwist T.σ u' v' ρ * s) c₁ F₁ lab.2.1).domCoprod (c1Map ρ h s c F₂ lab.2.2))).domDomCongr
            finSumFinEquiv
      | none => 0

/-- **The values of the discs of an arrangement at their stations**: every disc at its right offset and at its
station, found from `c` by the matchings of the numbered fronts and legs to its right. -/
def c1Vals : (ρ : H) → (c : Fin M.blocks) → {u v : List (Fin n)} → (F : C1Front S u v) →
    F.Local readers R.Perms → F.Filling readers R.Perms → Fin F.holes → M.PRow
  | ρ, c, _, _, .disc _ _, lab, x => fun _ => stationRow ML T mat A readers hreaders ρ x.1 x.2 lab.2.1 lab.2.2 c
  | _, _, _, _, .leg _, _, _ => fun i => Fin.elim0 i
  | ρ, c, _, _, .tensor (v' := v') F₁ F₂, lab, x =>
      Fin.append
        (c1Vals (leftLift T.σ v' ρ)
          ((M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c).getD c) F₁ lab.2.1 x.1)
        (c1Vals ρ c F₂ lab.2.2 x.2)

/-- **The map `Λ_𝐥` of a construction (C1)** at the right offset `ρ` and the station `c`: the tensor steps of the
arrangement followed by the composite step with the local tensor in its port `Λ'` at its local labels. It is a
multilinear map in the values of the discs at their stations, and it is determined by `Λ'` and its labels, the
ports, fronts, numbers and lists of the arrangement (`C1Front.Local`), the right offset and the station: the discs
enter only through their values. -/
def rule1Map (ρ : H) (c : Fin M.blocks) {u w v : List (Fin n)} (Λ' : Expr S u w) (μΛ : Expr.Labels R.Perms readers Λ')
    (F : C1Front S w v) (lab : F.Local readers R.Perms) :
    MultilinearMap (RingHom.id L.K) (fun _ : Fin F.holes => M.PRow) M.PRow :=
  (compPL (T.word w (leftLift T.σ w ρ))
      (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ Λ' μΛ 1 1))).compMultilinearMap
    (c1Map ML T mat A readers hreaders act ρ 1 1 c F lab)

variable {ML T mat A readers hreaders act}

theorem mrow_typedVal_lin {lin lin' : H} (e : lin = lin') (ρ : H) {u v : List (Fin n)} (D : Expr S u v)
    (μ : Expr.Labels R.Perms readers D) (h : R.Perms) (s : H) (sv : SelWord R)
    (ev : sv.letters = T.word v (leftLift T.σ v ρ)) (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ D μ h s) sv ev c =
      ML.mrow (T.typedVal laws mat A readers hreaders lin' ρ D μ h s) sv ev c := by
  subst e
  rfl

theorem c1Map_tensor_none (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) {u v u' v' : List (Fin n)}
    (F₁ : C1Front S u v) (F₂ : C1Front S u' v') (lab : (C1Front.tensor F₁ F₂).Local readers R.Perms)
    (hc : M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c = none) :
    c1Map ML T mat A readers hreaders act ρ h s c (.tensor F₁ F₂) lab = 0 := by
  simp only [c1Map, hc]

theorem c1Map_tensor_some (ρ : H) (h : R.Perms) (s : H) (c c₁ : Fin M.blocks) {u v u' v' : List (Fin n)}
    (F₁ : C1Front S u v) (F₂ : C1Front S u' v') (lab : (C1Front.tensor F₁ F₂).Local readers R.Perms)
    (hc : M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c = some c₁)
    (X₁ : Fin F₁.holes → M.PRow) (X₂ : Fin F₂.holes → M.PRow) :
    c1Map ML T mat A readers hreaders act ρ h s c (.tensor F₁ F₂) lab (Fin.append X₁ X₂) =
      M.tensP hsize (T.word u (leftLift T.σ (u ++ u') ρ * s)) (T.word u' (leftLift T.σ u' ρ * s)) c₁
        (c1Map ML T mat A readers hreaders act (leftLift T.σ v' ρ)
          (F₂.topList lab.2.2 * act (nodeTwist T.σ u' v' ρ) h) (nodeTwist T.σ u' v' ρ * s) c₁ F₁ lab.2.1 X₁)
        (c1Map ML T mat A readers hreaders act ρ h s c F₂ lab.2.2 X₂) := by
  simp only [c1Map, hc]
  erw [MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply, MultilinearMap.domCoprod_apply,
    TensorProduct.lift.tmul, LinearMap.compr₂_apply, LinearMap.id_apply, tensPB_apply]
  congr 2
  · funext i
    exact Fin.append_left X₁ X₂ i
  · funext i
    exact Fin.append_right X₁ X₂ i

theorem leftLift_tensorIn (σ : Fin n → H) (u u' v' : List (Fin n)) (ρ s : H) :
    leftLift σ (u ++ u') ρ * s = leftLift σ u (leftLift σ v' ρ) * (nodeTwist σ u' v' ρ * s) := by
  simp [leftLift, nodeTwist, wordPerm_append, mul_assoc]

/-- **The tensor steps of an arrangement** (the recursion of Rule 1 over the tensor products of a construction (C1)):
at consistent labels, with the lists of the local labels at the tops of the discs and the letters of the front
lines, the value of the arrangement at the station `c` is its map `Λ_𝐥` at the values of its discs at their
stations. -/
theorem mrow_c1Front (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) {u v : List (Fin n)} (F : C1Front S u v)
      (lab : F.Local readers R.Perms) (x : F.Filling readers R.Perms),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (F.expr x) (F.labels lab x) →
      F.FillTops lab x →
      (∀ y ∈ T.selWord readers hreaders (F.tsel lab) (leftLift T.σ v ρ), M.isLine y.1) →
      ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ (F.expr x) (F.labels lab x) h s)
          (T.selWord readers hreaders (F.tsel lab) (leftLift T.σ v ρ))
          (T.letters_selWord readers hreaders _ _ (F.tsel_letters lab)) c =
        c1Map ML T mat A readers hreaders act ρ h s c F lab (c1Vals ML T mat A readers hreaders ρ c F lab x)
  | ρ, h, s, c, _, _, .disc u v, lab, x, _, _, _ => by
      rw [T.mrow_typedVal_split ML hA ρ _ _ h s _ _ c]
      rfl
  | ρ, h, s, c, _, _, .leg E, lab, x, _, _, _ => rfl
  | ρ, h, s, c, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') F₁ F₂, lab, x, hc, ht, hl => by
      have hsel : T.selWord readers hreaders (C1Front.tsel (.tensor F₁ F₂) lab) (leftLift T.σ (v ++ v') ρ) =
          T.selWord readers hreaders (F₁.tsel lab.2.1) (leftLift T.σ v (leftLift T.σ v' ρ)) ++
            T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ) := by
        rw [← leftLift_append]
        exact T.selWord_append readers hreaders _ _ _ _ (by
          rw [F₁.tsel_letters lab.2.1, wordPerm_mul_leftLift_append])
      have ev₁ := T.letters_selWord readers hreaders (F₁.tsel lab.2.1) (leftLift T.σ v (leftLift T.σ v' ρ))
        (F₁.tsel_letters lab.2.1)
      have ev₂ := T.letters_selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ) (F₂.tsel_letters lab.2.2)
      have ev : (T.selWord readers hreaders (F₁.tsel lab.2.1) (leftLift T.σ v (leftLift T.σ v' ρ)) ++
          T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)).letters =
          T.word (v ++ v') (leftLift T.σ (v ++ v') ρ) := by
        rw [← hsel]
        exact T.letters_selWord readers hreaders _ _ (C1Front.tsel_letters (.tensor F₁ F₂) lab)
      rw [ML.mrow_congr_sel _ hsel _ ev]
      rw [hsel] at hl
      have hl₁ : ∀ y ∈ T.selWord readers hreaders (F₁.tsel lab.2.1) (leftLift T.σ v (leftLift T.σ v' ρ)),
          M.isLine y.1 := fun y hy => hl y (List.mem_append_left _ hy)
      have hl₂ : ∀ y ∈ T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ), M.isLine y.1 :=
        fun y hy => hl y (List.mem_append_right _ hy)
      change _ = c1Map ML T mat A readers hreaders act ρ h s c (.tensor F₁ F₂) lab
        (Fin.append (c1Vals ML T mat A readers hreaders (leftLift T.σ v' ρ)
          ((M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c).getD c) F₁ lab.2.1 x.1)
          (c1Vals ML T mat A readers hreaders ρ c F₂ lab.2.2 x.2))
      rcases hc₁ : M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c with _ | c₁
      · rw [c1Map_tensor_none ρ h s c F₁ F₂ lab hc₁]
        refine ML.mrow_eq_zero_of_leftOf _ _ _ c ?_
        rw [MoritaLines.leftOf_append, hc₁]
        rfl
      · rw [c1Map_tensor_some ρ h s c c₁ F₁ F₂ lab hc₁]
        change ML.mrow (T.typedVal laws mat A readers hreaders _ ρ (Expr.tensor (F₁.expr x.1) (F₂.expr x.2))
          (lab.1, F₁.labels lab.2.1 x.1, F₂.labels lab.2.2 x.2) h s) _ ev c = _
        rw [T.mrow_typedVal_tensor (hreaders := hreaders) ML hA hT ρ (F₁.expr x.1) (F₂.expr x.2)
          (lab.1, F₁.labels lab.2.1 x.1,
          F₂.labels lab.2.2 x.2) hc h s _ _ ev₁ ev₂ hl₁ hl₂ ev c c₁ hc₁]
        simp only [Option.getD_some]
        congr 1
        · rw [mrow_typedVal_lin (leftLift_tensorIn T.σ u u' v' ρ s)]
          rw [F₂.top_labels lab.2.2 x.2 ht.2]
          exact mrow_c1Front hA hT _ _ _ c₁ F₁ lab.2.1 x.1 hc.1 ht.1 hl₁
        · exact mrow_c1Front hA hT ρ h s c F₂ lab.2.2 x.2 hc.2.1 ht.2 hl₂

/-- **Rule 1: a local tensor** (Lemma 14.50). Let the disc `Δ` be obtained by (C1) from the local tensor in its port
`Λ'` (an identity where there is none) and the discs `Δ₁, …, Δₘ` of the arrangement `F`, with the legs of `Λ'` in its
front: `T_Δ = (T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ}) ∘ Λ'`. At consistent labels of `Δ`, the discs carrying the lists of the local labels
and the letters of the front being lines, for every station `c` of `Δ` at the right offset `ρ`
`val_Δ(z, c) = Λ_𝐥(val_{Δ₁}(z, c_{Δ₁}), …, val_{Δₘ}(z, c_{Δₘ}))`, where `c_{Δⱼ}` is obtained from `c` by the matchings
of the fronts and legs to the right of the front of `Δⱼ` (`c1Vals`), and `Λ_𝐥 = rule1Map …` is multilinear,
determined by `Λ'`, the patterns of the ports, the stations and the local labels; it is zero where a matching has
no summand (`c1Map_tensor_none`), and the value is zero where the lists do not compose
(`stationRow_eq_zero_of_not_consistent`). -/
theorem rule1 (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (c : Fin M.blocks)
    {u w v : List (Fin n)} (Λ' : Expr S u w) (μΛ : Expr.Labels R.Perms readers Λ') (F : C1Front S w v)
    (lab : F.Local readers R.Perms) (x : F.Filling readers R.Perms) (k : R.Perms)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp Λ' (F.expr x))
      (k, μΛ, F.labels lab x))
    (ht : F.FillTops lab x)
    (hl : ∀ y ∈ T.selWord readers hreaders (F.tsel lab) (leftLift T.σ v ρ), M.isLine y.1) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp Λ' (F.expr x)) (k, μΛ, F.labels lab x) (F.tsel lab)
        (F.tsel_letters lab) c =
      rule1Map ML T mat A readers hreaders act ρ c Λ' μΛ F lab (c1Vals ML T mat A readers hreaders ρ c F lab x) := by
  unfold stationRow rule1Map
  rw [T.mrow_typedVal_comp (hreaders := hreaders) ML hA _ ρ Λ' (F.expr x) (k, μΛ, F.labels lab x) hc 1 1 _ _ c,
    LinearMap.compMultilinearMap_apply, compPL_apply]
  congr 1
  rw [mrow_typedVal_lin (mul_one (leftLift T.σ w ρ)).symm]
  exact mrow_c1Front hA hT ρ 1 1 c F lab x hc.2.1 ht hl

/-- The probe row of the zero matrix is zero. -/
theorem mrow_zero {u v : List (Fin R.letters)} (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks) :
    ML.mrow (0 : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) sv ev c = 0 := by
  funext p o q
  unfold MultLines.mrow MultLines.basisRow
  have h0 : ∀ y : R.Reg × WordIdx R.letterDim u → L.K,
      (0 : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) *ᵥ y =
        (0 : L.K) • (0 : R.Reg × WordIdx R.letterDim v → L.K) := fun y => by
    rw [Matrix.zero_mulVec, zero_smul]
  simp only [h0, ML.basisCoef_smul, zero_mul]
  split_ifs <;> rfl

/-- **The value of a disc vanishes where its lists do not compose**: at labels that are not consistent at a lift
the value of the disc at every station is zero. -/
theorem stationRow_eq_zero_of_not_consistent (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {u v : List (Fin n)} (D : Expr S u v) (μ : Expr.Labels R.Perms readers D) (tw : TSel readers)
    (hw : tw.letters = v) (c : Fin M.blocks)
    (h : ¬ R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ D μ) :
    stationRow ML T mat A readers hreaders ρ D μ tw hw c = 0 := by
  have h0 : T.unitL laws mat A readers hreaders ρ D μ = 0 := by
    change atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ D μ) = 0
    rw [R.liftTerm_eq_zero_of_not_consistentNode laws T.dim T.σ (T.passage laws) mat A act readers
      (T.liftedReader readers hreaders) hA.one hA.mul hA.mul_adj hA.mul_hom hA.slotAction (T.passLeft_passage laws)
      (fun w b d g => wordPassageAt_twist hT hA w b d g)
      (fun l a i => T.twistedBy_liftedReader laws readers hreaders l a i) ρ D μ h]
    ext p q
    simp [atUnit]
  unfold stationRow LiftedLetters.typedVal
  rw [h0, Matrix.zero_mul]
  exact mrow_zero (ML := ML) _ _ c

end Lifted

end SymPlGH.Paper.StepsDiscs
