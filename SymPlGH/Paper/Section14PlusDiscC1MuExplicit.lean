module

public import SymPlGH.Paper.Section14PlusDiscC1DecodePlus

/-!
# The labels of the local tensor of a key of Rule 1 in explicit form (proof of Lemma 14.36)

The labels of the local tensor of a disc standing in the closed expression are the completion of the prescription of
the root at its coordinates (`DiscAt.fillL`). A local label that determines the codes at the variables of the local
tensor and the names of the runs at its hidden readers gives the labels of the local tensor of the key explicitly: the
completion of the prescription read off the local label (`c1PresOf`: the code at a variable, the name at a hidden
reader, none elsewhere), with the colour readers replaced and read with mirrors (`c1MuLamOf`).

* `cast_comp_labels_fst_eq`, `dropLab_toMirrors_eq_cast`, `c1PlusMu_fst`: the labels of the local tensor of a key are
  those of the local tensor read with mirrors, with the colour readers replaced;
* `c1MuLamOf_eq`: **at a tuple of `Inv` whose codes and names at the coordinates of the local tensor are those read off
  the local label, the explicit labels are the labels of the local tensor of the key**;
* `c1NameOfTurns`, `c1MuLamOf_eq_turns`: the same with the names read at the listed turns covering the hidden readers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations

/-! ## Labels with mirrors at the local tensor of a composite -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- The labels of the local tensor of a composite carried along an equality of composites are carried along the
equality of the local tensors. -/
theorem cast_comp_labels_fst_eq {u w v : List (Fin n)} {f f' : Expr S u w} {g g' : Expr S w v}
    (h : Expr.comp f g = Expr.comp f' g') (hf : f = f') (x : Expr.Labels G readers (Expr.comp f g)) :
    (cast (congrArg (Expr.Labels G readers) h) x).2.1 = cast (congrArg (Expr.Labels G readers) hf) x.2.1 := by
  cases h
  rfl

/-- **Replacing readers after reading with mirrors is replacing them before**, along `toMirrors_dropReads`. -/
theorem dropLab_toMirrors_eq_cast {Lp : PlanarCounting.Statement.ExactFieldPresentation} (Rd : RecordDatum Lp)
    (Q : ℕ → Bool) {u v : List (Fin Rd.letters)} (e : Expr Rd.signature u v)
    (ℓ : Expr.Labels Rd.Perms Rd.readerCount e) :
    dropLab Q (Rd.toMirrors e) (Rd.labelsToMirrors e ℓ) =
      cast (congrArg (Expr.Labels Rd.withMirrors.Perms Rd.withMirrors.readerCount) (toMirrors_dropReads Rd Q e))
        (Rd.labelsToMirrors (dropReads Q e) (dropLab Q e ℓ)) := by
  have h := labelsToMirrors_dropLab Rd Q e ℓ
  rw [Sigma.mk.inj_iff] at h
  exact (eq_of_heq ((cast_heq _ _).trans h.2)).symm

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The untyped datum. -/
local notation "𝐔" => plusRD X R ex
/-- The number of the codes. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}

variable {u w v : List (Fin (𝐔).letters)} {eΛ₀ : Expr (𝐔).signature u w} {eb₀ : Expr (𝐔).signature w v}
  {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
  (lw : List W' → List (Fin (𝐔).letters)) (b : Body W' A') (Q : ℕ → Bool)

/-- **The labels of the local tensor of a key of Rule 1** are the labels of the local tensor with the colour readers
replaced, read with mirrors. -/
theorem c1PlusMu_fst (ℓ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)) :
    (c1PlusMu Q ℓ).2.1 = dropMirrorLab (𝐔) (fun i => Q (i + 1)) eΛ₀ (dropLab (fun i => Q (i + 1)) eΛ₀ ℓ.2.1) :=
  cast_comp_labels_fst_eq (toMirrors_dropReads (𝐔) Q (Expr.comp eΛ₀ eb₀))
    (toMirrors_dropReads (𝐔) (fun i => Q (i + 1)) eΛ₀) _

variable (E ps) in
/-- **The prescription read off a local label** at a coordinate: at the coordinate of a variable of the text the code
`codeF l` of the variable, at every other reader the name `nameF l` at the coordinate, none elsewhere (the form of
`plusRootPres`). -/
def c1PresOf {Λs : Type} (codeF : Λs → Fin ps.length → Fin 𝐝) (nameF : Λs → ℕ → Fin 𝐝) (l : Λs) (i : ℕ) :
    Option (Fin 𝐝) :=
  open Classical in
  if h : ∃ j : Fin ps.length, ps.get j = i then some (codeF l (Classical.choose h))
  else if ∃ x, (𝐓𝐋𝐔).kindAt 1 E i = .reader x then some (nameF l i) else none

variable (E) in
/-- The completion of the prescription read off a local label at the coordinates of the local tensor (from `o + 1`) at
the right lift `r'`. -/
def c1FillLam (o : ℕ) (r' : Equiv.Perm (ClassVariant D DL DR C)) {Λs : Type} (codeF : Λs → Fin ps.length → Fin 𝐝)
    (nameF : Λs → ℕ → Fin 𝐝) (l : Λs) : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) eΛ₀ :=
  SymPlGH.Evaluation.Odd.Record.fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex))
    (plusRD_readerCount_pos X R ex) (plusAct X R ex) (fun i => c1PresOf E ps codeF nameF l (i + 1 + o)) r' eΛ₀

set_option maxHeartbeats 4000000 in
variable (E) in
/-- **The explicit labels of the local tensor of a key of Rule 1** at a local label: the completion at the right lift
`r'` of the prescription read off the local label at the coordinates of the local tensor (from `o + 1`), read with
mirrors, with the colour readers replaced. -/
def c1MuLamOf {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a) (o : ℕ)
    (r' : Equiv.Perm (ClassVariant D DL DR C)) {Λs : Type} (codeF : Λs → Fin ps.length → Fin 𝐝)
    (nameF : Λs → ℕ → Fin 𝐝) (l : Λs) :
    Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (c1KeyLam hw lw b (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀) harr) :=
  castOutLab (G := (plusTDatum X R ex).Perms) (readers := 𝐫𝐝) (c1Key_src hw lw b (c1PlusBody Q eΛ₀ eb₀) harr)
    (c1PlusLam Q eΛ₀)
    (dropMirrorLab (𝐔) (fun i => Q (i + 1)) eΛ₀
      (dropLab (fun i => Q (i + 1)) eΛ₀ (c1FillLam E (eΛ₀ := eΛ₀) o r' codeF nameF l)))

/-- **The prescription read off the local label of a tuple is that of the root** at the coordinates of the local
tensor that are not replaced. -/
theorem c1PresOf_eq (hid : 𝒵 → ℕ → Fin 𝐝) {o : ℕ} {Λs : Type} (codeF : Λs → Fin ps.length → Fin 𝐝)
    (nameF : Λs → ℕ → Fin 𝐝) (loc : 𝒵 → Λs) (z : 𝒵)
    (hcode : ∀ j : Fin ps.length, o + 1 ≤ ps.get j → ps.get j < o + 1 + Expr.arity eΛ₀ →
      codeF (loc z) j = plusCodes ws hE z j)
    (hname : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) → nameF (loc z) (i + 1 + o) = hid z (i + 1 + o))
    (i : ℕ) (hi : i < Expr.arity eΛ₀) (hd : ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i) :
    c1PresOf E ps codeF nameF (loc z) (i + 1 + o) = plusRootPres ws hE hid z (i + 1 + o) := by
  by_cases hsel : ∃ j : Fin ps.length, ps.get j = i + 1 + o
  · obtain ⟨j, hj⟩ := hsel
    rw [← hj, plusRootPres_sel]
    unfold c1PresOf
    rw [dite_eq_left_of_eq_true (eq_true ⟨j, rfl⟩)]
    have hc' : Classical.choose (⟨j, rfl⟩ : ∃ j' : Fin ps.length, ps.get j' = ps.get j) = j :=
      ps_get_injective (hE := hE) (Classical.choose_spec (⟨j, rfl⟩ : ∃ j' : Fin ps.length, ps.get j' = ps.get j))
    rw [hc', hcode j (by omega) (by omega)]
  · by_cases hrd : ∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x
    · obtain ⟨x, hx⟩ := hrd
      rw [plusRootPres_hidden hid z hsel hx]
      unfold c1PresOf
      rw [dite_eq_right_of_eq_false (eq_false hsel), ite_eq_left_of_eq_true _ _ (eq_true ⟨x, hx⟩),
        hname i hi hd (fun j hj => hsel ⟨j, hj⟩) ⟨x, hx⟩]
    · have e1 : plusRootPres ws hE hid z (i + 1 + o) = none := by
        unfold plusRootPres
        rw [dite_eq_right_of_eq_false (eq_false hsel), ite_eq_right_of_eq_false _ _ (eq_false hrd)]
      unfold c1PresOf
      rw [dite_eq_right_of_eq_false (eq_false hsel), ite_eq_right_of_eq_false _ _ (eq_false hrd), e1]

set_option maxHeartbeats 4000000 in
/-- The explicit labels are the labels of the local tensor of the key at labels of the composite whose labels of the
local tensor agree with the completion off the replaced readers. -/
theorem c1MuLamOf_eq_of_drop {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a)
    {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)} {Λs : Type} {codeF : Λs → Fin ps.length → Fin 𝐝}
    {nameF : Λs → ℕ → Fin 𝐝} {l : Λs} (ℓ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀))
    (H : dropLab (fun i => Q (i + 1)) eΛ₀ (c1FillLam E (eΛ₀ := eΛ₀) o r' codeF nameF l) =
      dropLab (fun i => Q (i + 1)) eΛ₀ ℓ.2.1) :
    c1MuLamOf E hw lw b Q harr o r' codeF nameF l = c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q ℓ) := by
  unfold c1MuLamOf c1KeyMuLam
  exact congrArg (castOutLab _ _)
    ((congrArg (dropMirrorLab (𝐔) (fun i => Q (i + 1)) eΛ₀) H).trans (c1PlusMu_fst Q ℓ).symm)

set_option maxHeartbeats 4000000 in
/-- **The explicit labels at the local label of a tuple are the labels of the local tensor of the key** (Lemmas 14.47,
14.50, 14.55): for the disc `comp eΛ₀ eb₀` of the key standing in the closed expression at the offset `o` and the right
lift `r'`, at a tuple whose codes at the variables among the coordinates of the local tensor are `codeF (loc z)` and
whose names of the runs at the hidden readers of the local tensor that are not replaced are `nameF (loc z)`. -/
theorem c1MuLamOf_eq (hid : 𝒵 → ℕ → Fin 𝐝)
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a)
    {Λs : Type} (codeF : Λs → Fin ps.length → Fin 𝐝) (nameF : Λs → ℕ → Fin 𝐝) (loc : 𝒵 → Λs) (z : 𝒵)
    (hcode : ∀ j : Fin ps.length, o + 1 ≤ ps.get j → ps.get j < o + 1 + Expr.arity eΛ₀ →
      codeF (loc z) j = plusCodes ws hE z j)
    (hname : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) → nameF (loc z) (i + 1 + o) = hid z (i + 1 + o)) :
    c1MuLamOf E hw lw b Q harr o r' codeF nameF (loc z) = c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (lab z)) := by
  have hl := hD.fillL (plusRootPres ws hE hid) rfl
  have H : dropLab (fun i => Q (i + 1)) eΛ₀ (c1FillLam E (eΛ₀ := eΛ₀) o r' codeF nameF (loc z)) =
      dropLab (fun i => Q (i + 1)) eΛ₀ (lab z).2.1 := by
    rw [hl]
    refine dropLab_fillL_congr (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex)) (plusRD_readerCount_pos X R ex)
      (plusAct X R ex) _ _ _ r' eΛ₀ fun i hi hd => ?_
    exact c1PresOf_eq Q hid codeF nameF loc z hcode hname i hi hd
  exact c1MuLamOf_eq_of_drop hw lw b Q harr (lab z) H

/-! ## Names read at the listed turns -/

/-- **The name at a coordinate read at the listed turns**: the name `nmF l m` at the first listed turn `m` with the
turn coordinate `wc[m]` at the coordinate, the code of the unit if there is none. -/
def c1NameOfTurns {Λs : Type} (wc js : List ℕ) (nmF : Λs → ℕ → Fin 𝐝) (l : Λs) (i : ℕ) : Fin 𝐝 :=
  match js.find? (fun m => wc.getD m 0 == i) with
  | some m => nmF l m
  | none => textLabelCode (plusTDatum X R ex) 1

set_option maxHeartbeats 4000000 in
/-- **The explicit labels with the names read at the listed turns** (Lemmas 14.47, 14.50, 14.55): as `c1MuLamOf_eq`,
with the names of the runs at the hidden readers of the local tensor that are not replaced read at the listed turns
`js` that cover them (`hcov`), where the names `nmF (loc z)` are those of the runs at the turn coordinates. -/
theorem c1MuLamOf_eq_turns (hid : 𝒵 → ℕ → Fin 𝐝)
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a) (wc js : List ℕ)
    (hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) → ∃ m ∈ js, wc.getD m 0 = i + 1 + o)
    {Λs : Type} (codeF : Λs → Fin ps.length → Fin 𝐝) (nmF : Λs → ℕ → Fin 𝐝) (loc : 𝒵 → Λs) (z : 𝒵)
    (hcode : ∀ j : Fin ps.length, o + 1 ≤ ps.get j → ps.get j < o + 1 + Expr.arity eΛ₀ →
      codeF (loc z) j = plusCodes ws hE z j)
    (hnm : ∀ m ∈ js, nmF (loc z) m = hid z (wc.getD m 0)) :
    c1MuLamOf E hw lw b Q harr o r' codeF (c1NameOfTurns wc js nmF) (loc z) =
      c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (lab z)) := by
  refine c1MuLamOf_eq hw lw b Q hid hD harr codeF _ loc z hcode fun i hi hd hnv hrd => ?_
  obtain ⟨m, hm, he⟩ := hcov i hi hd hnv hrd
  unfold c1NameOfTurns
  cases hf : js.find? (fun m => wc.getD m 0 == i + 1 + o) with
  | none =>
      exact absurd (by simpa using he) (by simpa using List.find?_eq_none.mp hf m hm)
  | some m' =>
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      simp only [beq_iff_eq] at h1
      simp only
      rw [hnm m' h2, h1]

end SymPlGH.Paper.Section14Record
