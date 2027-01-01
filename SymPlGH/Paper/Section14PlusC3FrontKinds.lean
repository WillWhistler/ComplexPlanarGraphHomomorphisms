module

public import SymPlGH.Paper.Section14PlusC3FrontNums
public import SymPlGH.Paper.Section14PlusKeyFacts

/-!
# The kinds of the front variables are the kind indices of the letters of the front (proof of Lemma 14.36)

The lifted letters of the route read the datum letter `j` at the lift `l` as the typed letter of its letter at `l`;
the names of the route have no repeats, so the datum letter is determined by its typed letter at any lift
(`routeLifted_lo_letter_eq`). A label whose kind at some lift is a reader has the kind index of a reader of a letter
whose typed letter it reads (`kindIdx_of_liftKinds_reader`, `kindIdx_of_kindAt_reader`). So when the readers at the front
variables are the letters of a front at their lifts, the kind indices there are the letters of the front
(`plusFrontVarsKinds_kindIdx`), and the numbers of the front at its front variables are read there off the labelling of
the root (`plusFrontVarNums_readAt_kinds`, `plusKey_frontVarNums_readAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

/-! ## The typed letter determines the datum letter -/

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V)

/-- **The typed letter of a datum letter at any lift determines the datum letter**, the names having no repeats: two
datum letters read as the same typed letter at two lifts are equal. -/
theorem routeLifted_lo_letter_eq (hnd : names.Nodup) {l l' : Equiv.Perm V} {a b : Fin (2 * names.length)}
    (h : (routeLifted C f conj s).lo l a = (routeLifted C f conj s).lo l' b) : a = b := by
  change C.lo (typedLetter s (untypedLetter a) l) = C.lo (typedLetter s (untypedLetter b) l') at h
  have hma : (typedLetter s (untypedLetter a) l).1 ∈ typedNames V names :=
    typedName_mem V (List.getElem_mem _) _
  have hmb : (typedLetter s (untypedLetter b) l').1 ∈ typedNames V names :=
    typedName_mem V (List.getElem_mem _) _
  have ha' : (typedNames V names).idxOf (typedLetter s (untypedLetter a) l).1 < (typedNames V names).length :=
    List.idxOf_lt_length_iff.mpr hma
  have hb' : (typedNames V names).idxOf (typedLetter s (untypedLetter b) l').1 < (typedNames V names).length :=
    List.idxOf_lt_length_iff.mpr hmb
  have hia : C.nameIdx (typedLetter s (untypedLetter a) l).1 = ⟨_, ha'⟩ := by simp [EvenDatumCore.nameIdx, ha']
  have hib : C.nameIdx (typedLetter s (untypedLetter b) l').1 = ⟨_, hb'⟩ := by simp [EvenDatumCore.nameIdx, hb']
  have ho := congrArg orientOf h
  have hn := congrArg nameOf h
  simp only [EvenDatumCore.lo, nameOf_nameLetter, orientOf_nameLetter, hia, hib] at ho hn
  have e1 : (typedLetter s (untypedLetter a) l).1 = (typedLetter s (untypedLetter b) l').1 := by
    have hv : (typedNames V names).idxOf (typedLetter s (untypedLetter a) l).1 =
        (typedNames V names).idxOf (typedLetter s (untypedLetter b) l').1 := congrArg Fin.val hn
    have h1 := List.getElem_idxOf ha'
    have h2 := List.getElem_idxOf hb'
    simp only [hv] at h1
    exact h1.symm.trans h2
  have e2 := congrArg (fun c => (Nat.unpair c).1) e1
  simp only [typedLetter, typedName_name, untypedLetter] at e2 ho
  have e3 : nameOf a = nameOf b := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e2)
  rw [← nameLetter_nameOf a, ← nameLetter_nameOf b, e3, ho]

end SymPlGH.Record.Direct

/-! ## The kind index of a label of reader kind -/

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (T : LiftedLetters R n H)

/-- **A label of reader kind at a lift has the kind index of a reader**: of a letter whose typed letter at some lift
the label reads. -/
theorem kindIdx_of_liftKinds_reader : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (p : ℕ) (x : Fin R.letters),
    (T.liftKinds ρ e)[p]? = some (.reader x) → ∃ (a : Fin n) (ρ' : H), (Expr.kindIdx e)[p]? = some a.succ ∧
      x = T.lo ρ' a
  | _, _, _, .coupon _, p, x, h => by
      rcases p with _ | p
      · simp [LiftedLetters.liftKinds] at h
      · simp [LiftedLetters.liftKinds] at h
  | _, _, _, .id _, p, x, h => by
      rcases p with _ | p
      · simp [LiftedLetters.liftKinds] at h
      · simp [LiftedLetters.liftKinds] at h
  | ρ, _, _, .read c, p, x, h => by
      rcases p with _ | _ | p
      · simp [LiftedLetters.liftKinds] at h
      · simp only [LiftedLetters.liftKinds, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, LabShape.reader.injEq] at h
        exact ⟨c, _, rfl, h.symm⟩
      · simp [LiftedLetters.liftKinds] at h
  | ρ, _, _, .comp f g, p, x, h => by
      rcases p with _ | p
      · simp [LiftedLetters.liftKinds] at h
      · simp only [LiftedLetters.liftKinds, List.getElem?_cons_succ] at h
        simp only [Expr.kindIdx, List.getElem?_cons_succ]
        by_cases hp : p < (T.liftKinds ρ f).length
        · rw [List.getElem?_append_left hp] at h
          rw [List.getElem?_append_left (by rw [Expr.length_kindIdx, ← T.length_liftKinds ρ]; exact hp)]
          exact kindIdx_of_liftKinds_reader ρ f p x h
        · rw [List.getElem?_append_right (by omega)] at h
          rw [List.getElem?_append_right (by rw [Expr.length_kindIdx, ← T.length_liftKinds ρ]; omega),
            Expr.length_kindIdx, ← T.length_liftKinds ρ]
          exact kindIdx_of_liftKinds_reader ρ g _ x h
  | ρ, _, _, .tensor (v' := v') f g, p, x, h => by
      rcases p with _ | p
      · simp [LiftedLetters.liftKinds] at h
      · simp only [LiftedLetters.liftKinds, List.getElem?_cons_succ] at h
        simp only [Expr.kindIdx, List.getElem?_cons_succ]
        by_cases hp : p < (T.liftKinds (leftLift T.σ v' ρ) f).length
        · rw [List.getElem?_append_left hp] at h
          rw [List.getElem?_append_left
            (by rw [Expr.length_kindIdx, ← T.length_liftKinds (leftLift T.σ v' ρ)]; exact hp)]
          exact kindIdx_of_liftKinds_reader _ f p x h
        · rw [List.getElem?_append_right (by omega)] at h
          rw [List.getElem?_append_right
              (by rw [Expr.length_kindIdx, ← T.length_liftKinds (leftLift T.σ v' ρ)]; omega),
            Expr.length_kindIdx, ← T.length_liftKinds (leftLift T.σ v' ρ)]
          exact kindIdx_of_liftKinds_reader ρ g _ x h

/-- **A coordinate of reader kind at a lift has the kind index of a reader** of a letter whose typed letter at some lift
the coordinate reads. -/
theorem kindIdx_of_kindAt_reader (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ) (x : Fin R.letters)
    (h : T.kindAt ρ e j = .reader x) :
    ∃ (a : Fin n) (ρ' : H), (Expr.kindIdx e).getD j 0 = a.succ ∧ x = T.lo ρ' a := by
  unfold LiftedLetters.kindAt at h
  rw [List.getD_eq_getElem?_getD] at h
  rcases hj : (T.liftKinds ρ e)[j]? with _ | y
  · rw [hj] at h
    exact absurd h (by simp)
  · rw [hj, Option.getD_some] at h
    subst h
    obtain ⟨a, ρ', hk, hx⟩ := kindIdx_of_liftKinds_reader T ρ e j x hj
    exact ⟨a, ρ', by rw [List.getD_eq_getElem?_getD, hk, Option.getD_some], hx⟩

end SymPlGH.Evaluation.Odd.Record

/-! ## The kind indices at the front variables -/

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations
open Matrix SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

/-- **The lifted letters of the expansion determine the letter**: two letters of the untyped datum read as the same
typed letter at two lifts are equal. -/
theorem plusLifted_lo_letter_eq {l l' : Equiv.Perm 𝐕} {a b : Fin (𝐔).letters}
    (h : (𝐓𝐋𝐔).lo l a = (𝐓𝐋𝐔).lo l' b) : a = b :=
  routeLifted_lo_letter_eq (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (routeNames_nodup X (routeTyping X)) h

/-- **The kind indices at the front variables are the letters of the front**: when the readers at the front variables
are the letters of a front at their lifts (`PlusFrontVarsKinds`), the kind index of the closed expression at the
coordinate `fv[m]` is the reader index of the `m`-th letter of the front. -/
theorem plusFrontVarsKinds_kindIdx (r₀ : Record) (t : PlusClosedText X Cp r₀) (ρ : Equiv.Perm 𝐕) :
    ∀ (ls : List (Fin (𝐔).letters)) (fv : List ℕ), PlusFrontVarsKinds X r₀ t ρ ls fv →
      ∀ m (hm : m < ls.length), (Expr.kindIdx t.E).getD (fv.getD m 0) 0 = (ls[m]).succ
  | [], _, _, m, hm => absurd hm (by simp)
  | b :: w, fv, ⟨_, hk, hrest⟩, m, hm => by
      rcases m with _ | m
      · obtain ⟨a, ρ', hki, hx⟩ := kindIdx_of_kindAt_reader (𝐓𝐋𝐔) 1 t.E _ _ hk
        have hab : b = a := plusLifted_lo_letter_eq X hx
        rw [hki, hab]
        rfl
      · have ih := plusFrontVarsKinds_kindIdx r₀ t ρ w fv.tail hrest m (by simp at hm; omega)
        have e : fv.getD (m + 1) 0 = fv.tail.getD m 0 := by cases fv <;> simp
        rw [e]
        simpa only [List.getElem_cons_succ] using ih

/-- **The numbers of a front at its front variables are read there off the labelling of the root**, when the readers at
the front variables are the letters of the front at their lifts and there is one front variable per letter. -/
theorem plusFrontVarNums_readAt_kinds (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (hid : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) (z : PlusTextTuple X r₀ t) (ρ : Equiv.Perm 𝐕)
    (ls : List (Fin (𝐔).letters)) (fv : List ℕ) (hk : PlusFrontVarsKinds X r₀ t ρ ls fv)
    (hl : fv.length = ls.length) :
    TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z))
      (frontOfNums ls (plusFrontVarNums X r₀ t hid fv z)) fv :=
  plusFrontVarNums_readAt X r₀ t hid z ls fv hl (plusFrontVarsKinds_kindIdx X r₀ t ρ ls fv hk)

set_option maxHeartbeats 4000000 in
/-- **The front of a key at its front variables is read off the labelling of the root** (the premise on the front of a
key in Rule 3 of the fold of Lemma 14.36, at the front numbers `plusFrontVarNums`): when the readers at the front
variables `fv` are the letters of the front of the disc of the key at their lifts and there is one front variable per
letter, the numbers of the front of the expansion at the key, at the front variables, are read at `fv` off the
labelling of the root. -/
theorem plusKey_frontVarNums_readAt {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hid : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid hid k)
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) (hv : k.1.Valid (𝐊 r₀))
    (z : PlusTextTuple X r₀ t) (ρ : Equiv.Perm 𝐕) (fv : List ℕ)
    (hk : PlusFrontVarsKinds X r₀ t ρ ((k.1.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf) fv)
    (hl : fv.length = (k.1.front (𝐊 r₀)).length) :
    TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z))
      (frontOfNums hex.choose.v (plusFrontVarNums X r₀ t hid fv z)) fv := by
  rw [(plusKey_port_front X hid h hdk hv _ hex.choose_spec).2]
  exact plusFrontVarNums_readAt_kinds X r₀ t hid z ρ _ fv hk (by rw [hl, List.length_map])

end SymPlGH.Paper.Section14Record
