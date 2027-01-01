module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesStepSound
public import SymPlGH.Paper.Section14RecordPlusEntryValuesFacts

/-!
# The value of a chain of one letter (Section 14.10, Lemma 14.47; Lemma 14.37)

A chain of letters of `D⁺` (`LetterChainOK`, its crossings passing the letters by `plusPasses`) is valued step by step
(`Record.stepPairOne`): a band by its pair, a crossing by the change of lift of its letter; inverted backwards. The
product of these values (`Record.stepsVal`, the first step applied first) follows the transport of the chain
(`pairChainOK_steps`): every letter of `D⁺` at the end of the chain is joined to its start with that value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

theorem forall₂_mem_plusD {α β : Type} {Rel : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ Rel l l' → ∀ {x' : β}, x' ∈ l' → ∃ x ∈ l, Rel x x'
  | [], [], .nil, _, h => by simp at h
  | a :: _, _ :: _, .cons hab hrest, x', h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨a, List.mem_cons_self, hab⟩
      · obtain ⟨x, hx, hr⟩ := forall₂_mem_plusD hrest h
        exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

/-- **The tables of the expansion with readers are tables of the tagged expansion**: the legs are readers,
selections and identities. -/
theorem mem_plusTagged_of_table (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K) {o l : ℕ}
    {s t : ℕ × Bool} (h : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0) :
    (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 := by
  obtain ⟨e, he, h1, h2⟩ := forall₂_mem_plusD (leaves_plusD Cat K r htr hcov) h
  rcases h2 with ⟨h3, -⟩ | h3
  · obtain ⟨a, b⟩ := e
    simp only at h1 h3
    subst h1 h3
    exact he
  · exfalso
    obtain ⟨⟨i, j, o', a, -, -, hd⟩, -⟩ := h3
    simp only at hd
    unfold Record.legD PlusCatalogue.stdLegS PlusCatalogue.stdLeg at hd
    split_ifs at hd

/-- **A free selection is a leaf.** -/
theorem mem_leavesFrom_of_freeSelects {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (o : ℕ) {e : ℕ × CExpr S}, e ∈ freeSelects c o → e ∈ leavesFrom c o
  | .comp f g, o, e, h => by
      simp only [freeSelects, List.mem_append] at h
      show e ∈ leavesFrom f o ++ leavesFrom g (o + leafCount f)
      rcases h with h | h
      · exact List.mem_append_left _ (mem_leavesFrom_of_freeSelects f o h)
      · split at h
        · simp at h
        · exact List.mem_append_right _ (mem_leavesFrom_of_freeSelects g _ h)
  | .tensor f g, o, e, h => by
      simp only [freeSelects, List.mem_append] at h
      show e ∈ leavesFrom f o ++ leavesFrom g (o + leafCount f)
      rcases h with h | h
      · exact List.mem_append_left _ (mem_leavesFrom_of_freeSelects f o h)
      · exact List.mem_append_right _ (mem_leavesFrom_of_freeSelects g _ h)
  | .select _, _, _, h => by simpa [freeSelects, leavesFrom] using h
  | .occ _, _, _, h => by simp [freeSelects] at h
  | .read _, _, _, h => by simp [freeSelects] at h
  | .identity _, _, _, h => by simp [freeSelects] at h
  | .cup _, _, _, h => by simp [freeSelects] at h
  | .cap _, _, _, h => by simp [freeSelects] at h
  | .table _ _ _, _, _, h => by simp [freeSelects] at h

/-- **The value of one step of a chain of one letter** at the text tuple `y`: at a band its pair, at a crossing the
change of lift of its letter `j` (continuing the letter `j - 1` of the source), inverted backwards; at a reader `1`. -/
def Record.stepPairOne (r : Record) (y : List (Fin d)) : FlowStep × Bool → RT.Perms ⋊[actHom hτ.act hτ.mul] G
  | (.band i k, dir) =>
      let v := bandPair hτ code (inProgram := inPC TL P.X (Record.tws Cat K r)) (outP := outPC TL P.X (Record.tws Cat K r))
        (X := P.X) (ws := Record.tws Cat K r) 1 (Record.plusD Cat K r) y i k
      if dir then v else v⁻¹
  | (.cross o j, dir) =>
      match leafAt TL (Record.tws Cat K r) (Record.plusD Cat K r) o with
      | some (ℓ, ρ) =>
          let v := liftPair hτ (wordPerm TL.σ ((inLettersC P.X (Record.tws Cat K r) ℓ).take (j - 1)) *
              permLift (inPC TL P.X (Record.tws Cat K r) ℓ) ρ)
            (wordPerm TL.σ ((outLettersC P.X (Record.tws Cat K r) ℓ).take j) *
              permLift (outPC TL P.X (Record.tws Cat K r) ℓ) ρ)
          if dir then v else v⁻¹
      | none => 1
  | (.read _, _) => 1

/-- **The value of a chain of one letter**: the product of the values of its steps, the first applied first. -/
def Record.stepsVal (r : Record) (y : List (Fin d)) : List (FlowStep × Bool) → RT.Perms ⋊[actHom hτ.act hτ.mul] G
  | [] => 1
  | st :: rest => Record.stepsVal r y rest * Record.stepPairOne Cat K TL hτ code r y st

section Single

variable (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- **A band step of one letter joins its two letters with the pair of the band.** -/
theorem pairChainOK_bandOne [RT.PrincipalReaders] (r : Record)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r)) (y : List (Fin d)) {i k : ℕ}
    {x z : ℕ × ℕ} (hs : StepJoins (Record.tws Cat K r) passes (Record.plusD Cat K r) (.band i k) x z) :
    PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x z
      (listHom hτ.act hτ.mul (bandPair hτ code (inProgram := inPC TL P.X (Record.tws Cat K r))
        (outP := outPC TL P.X (Record.tws Cat K r)) (X := P.X) (ws := Record.tws Cat K r) 1
        (Record.plusD Cat K r) y i k)) := by
  set ws := Record.tws Cat K r with hws
  set c := (Record.plusD Cat K r) with hc
  have hin : ∀ s, inPC TL P.X ws s = wordPerm TL.σ (inLettersC P.X ws s) := fun _ => rfl
  have hout : ∀ s, outPC TL P.X ws s = wordPerm TL.σ (outLettersC P.X ws s) := fun _ => rfl
  obtain ⟨Tl, Sr, hi, hx, hz⟩ := hs
  have hi' := hi
  rw [compPairs_eq_compInfo (outP := outPC TL P.X ws) 1 c 0 0, List.getElem?_map] at hi'
  obtain ⟨e, he, hTS⟩ := Option.map_eq_some_iff.mp hi'
  simp only [Prod.mk.injEq] at hTS
  obtain ⟨rfl, rfl⟩ := hTS
  have hem : e ∈ compInfo (outP := outPC TL P.X ws) 1 c 0 0 := List.mem_of_getElem? he
  have hty := letTyped_compInfo 1 c 0 0 htyp e hem
  obtain ⟨hsubf, hsubg⟩ := leafInfo_arms_sub 1 c 0 0 e hem
  rw [List.getElem?_map] at hx hz
  have hlen := length_runSrc_inL (X := P.X) (ws := ws) e.2.2.1 (e.2.2.2.2 + leafCount e.2.1)
  have hkl : k < inLen ws e.2.2.1 := by
    rw [← length_inLettersC P.X ws, ← hlen]
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp hz
    exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨a, ha⟩ : ∃ a, (inLettersC P.X ws e.2.2.1)[k]? = some a :=
    ⟨_, List.getElem?_eq_getElem (by rw [length_inLettersC]; exact hkl)⟩
  have hfol := follows_stepPerm_band hτ code hin hout 1 c y i k he hty ha
  have hbp : bandPair hτ code (inProgram := inPC TL P.X ws) (outP := outPC TL P.X ws) (X := P.X) (ws := ws) 1 c y i k =
      srcPair hτ code (inPC TL P.X ws) (outPC TL P.X ws) P.X ws e.1 (permLift (inPC TL P.X ws e.2.2.1) e.1) e.2.2.1
        (e.2.2.2.1 + nVars e.2.1) y k := by
    unfold bandPair
    rw [List.getD_eq_getElem?_getD, he]
    rfl
  refine ⟨[(.band i k, true)], ⟨z, ⟨_, _, hi, by rw [List.getElem?_map]; exact hx,
    by rw [List.getElem?_map]; exact hz⟩, rfl⟩,
    TL.lo (wordPerm TL.σ ((outLettersC P.X ws e.2.1).take k) * permLift (outPC TL P.X ws e.2.1) e.1) a,
    TL.lo (movesEnd (wordPerm TL.σ ((inLettersC P.X ws e.2.2.1).take k) * permLift (inPC TL P.X ws e.2.2.1) e.1)
      (srcMovesL TL code act (inPC TL P.X ws) (outPC TL P.X ws) P.X ws e.1 e.2.2.1 (e.2.2.2.1 + nVars e.2.1) y k)) a,
    ?_, ?_, slots_letterSort_lo hreaders _ _ a, ?_⟩
  · have hta : (outLettersC P.X ws e.2.1)[k]? = some a := by rw [hty]; exact ha
    refine LeafEntry.mono hsubf (leafEntry_tgt hout e.1 e.2.1 e.2.2.2.2 k hx ?_)
    rw [getElem?_word, hta]
    rfl
  · exact LeafEntry.mono hsubg (leafEntry_src code act hin e.1 e.2.2.1 _ (e.2.2.2.1 + nVars e.2.1) y k hz ha)
  · rw [chainTransport_single, hbp]
    exact hfol

/-- **A reader step of one letter joins its two letters with `1`**: at a reader or at a free selection of one letter. -/
theorem pairChainOK_readOne (r : Record) (y : List (Fin d)) {o : ℕ} {x z : ℕ × ℕ}
    (hs : StepJoins (Record.tws Cat K r) passes (Record.plusD Cat K r) (.read o) x z) :
    PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x z 1 := by
  set ws := Record.tws Cat K r with hws
  set c := (Record.plusD Cat K r) with hc
  obtain ⟨hm, rfl, rfl⟩ := hs
  have hsj : StepJoins ws passes c (.read o) (o, 1) (o, 0) := ⟨hm, rfl, rfl⟩
  have gen : ∀ (ℓ : CExpr P.R.signature) (a : Fin P.R.letters), (o, ℓ) ∈ leavesFrom c 0 →
      inLettersC P.X ws ℓ = [a] → outLettersC P.X ws ℓ = [a] →
      ((runSrc ws ℓ o)[0]?).map Prod.fst = some (o, 0) → ((runTgt ws ℓ o)[0]?).map Prod.fst = some (o, 1) →
      PairChainOK TL code act (inPC TL P.X ws) (outPC TL P.X ws) P.X ws passes 1 c y (o, 1) (o, 0) 1 := by
    intro ℓ a hl hinl houtl hsrc htgt
    have hl' := hl
    rw [leavesFrom_eq_leafInfo (outP := outPC TL P.X ws) 1 c 0] at hl'
    obtain ⟨e, he, he'⟩ := List.mem_map.mp hl'
    obtain ⟨o', ℓ', ρo⟩ := e
    simp only [Prod.mk.injEq] at he'
    obtain ⟨ho, hℓ⟩ := he'
    rw [ho, hℓ] at he
    have hio : inPC TL P.X ws ℓ = outPC TL P.X ws ℓ := by
      show wordPerm TL.σ (inLettersC P.X ws ℓ) = wordPerm TL.σ (outLettersC P.X ws ℓ)
      rw [hinl, houtl]
    have hb : (TL.word (outLettersC P.X ws ℓ) (permLift (outPC TL P.X ws ℓ) ρo))[0]? =
        some (TL.lo (wordPerm TL.σ [] * permLift (outPC TL P.X ws ℓ) ρo) a) := by
      rw [getElem?_word, houtl]
      rfl
    have hb' : (TL.word (inLettersC P.X ws ℓ) (permLift (inPC TL P.X ws ℓ) ρo))[0]? =
        some (TL.lo (wordPerm TL.σ [] * permLift (outPC TL P.X ws ℓ) ρo) a) := by
      rw [getElem?_word, hinl, hio]
      rfl
    refine ⟨[(.read o, true)], ⟨(o, 0), hsj, rfl⟩, _, _, ⟨_, he, 0, Or.inr ⟨htgt, hb⟩⟩,
      ⟨_, he, 0, Or.inl ⟨hsrc, hb'⟩⟩, rfl, ?_⟩
    simpa [chainTransport, stepPerm, stepMoves, movesPerm] using Follows.one (TL.lo (wordPerm TL.σ [] *
      permLift (outPC TL P.X ws ℓ) ρo) a)
  obtain ⟨a, hl | hl⟩ := hm
  · exact gen (.read a) a hl rfl rfl (by simp [runSrc, lettersAt]) rfl
  · exact gen (.select [a]) a (mem_leavesFrom_of_freeSelects c 0 hl) rfl rfl (by simp [runSrc, lettersAt])
      (by simp [runTgt])

end Single

/-- **A crossing step of one letter joins its two letters with the change of lift of the letter.** -/
theorem pairChainOK_crossOne [RT.PrincipalReaders] (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K)
    (hn0 : 0 < Cat.n0 r.program) (y : List (Fin d)) {o j : ℕ} {x z : ℕ × ℕ}
    (hs : StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r)
      (.cross o j) x z) :
    PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y x z
      (listHom hτ.act hτ.mul (Record.stepPairOne Cat K TL hτ code r y (.cross o j, true))) := by
  set ws := Record.tws Cat K r with hws
  set c := (Record.plusD Cat K r) with hc
  obtain ⟨l, s, t, hl, hj, hp, rfl, rfl⟩ := hs
  have hp' := hp
  obtain ⟨hj0, hcont⟩ := hp'
  have hl' := hl
  rw [leavesFrom_eq_leafInfo (outP := outPC TL P.X ws) 1 c 0] at hl'
  obtain ⟨e, he, he'⟩ := List.mem_map.mp hl'
  obtain ⟨o', ℓ', ρo⟩ := e
  simp only [Prod.mk.injEq] at he'
  obtain ⟨ho, hℓ⟩ := he'
  rw [ho, hℓ] at he
  have hla := leafAt_of_mem TL he
  have hlT := mem_plusTagged_of_table Cat K htr r hcov hl
  have hjs : (j - 1) + 1 ≤ (portWordAt ws s).length := by
    rcases blk_table (Record.plusTagged_blk htr r hcov) 0 hlT with hg | ⟨a, -, hsa, rfl⟩
    · have := (crossShape_letters (goodTable_shape (Cat := Cat) (ws := r.program) (s := s) (t := t) hg hn0)).1
      have hlen : (portWordAt ws t).length = (portWordAt ws s).length := this
      omega
    · exfalso; rw [hsa] at hcont; unfold tableCont at hcont; simp at hcont; omega
  have h := pairChainOK_cross code act (plusPasses ws) hτ (inProgram := inPC TL P.X ws) (X := P.X) (js₀ := j - 1) (j₀ := j) 1 c y he
    (show j + 1 ≤ (portWordAt ws t).length by omega) hjs
    (fun q hq => by
      have : q = 0 := by omega
      subst this
      simpa using plusTable_letters Cat K htr r hcov hn0 hlT hp hj)
    (fun q hq => by have : q = 0 := by omega
                    subst this; simpa using hcont)
    (fun q hq => by have : q = 0 := by omega
                    subst this; simpa using hp) (q := 0) (by omega)
  rw [Nat.add_zero, Nat.add_zero] at h
  rw [hcont]
  simp only [Record.stepPairOne]
  rw [show leafAt TL (Record.tws Cat K r) (Record.plusD Cat K r) o = some (CExpr.table l s t, ρo) from hla]
  exact h

theorem stepPairOne_false (r : Record) (y : List (Fin d)) (st : FlowStep) :
    Record.stepPairOne Cat K TL hτ code r y (st, false) = (Record.stepPairOne Cat K TL hτ code r y (st, true))⁻¹ := by
  cases st with
  | band i k => simp [Record.stepPairOne]
  | cross o j =>
      simp only [Record.stepPairOne]
      split <;> simp
  | read o => simp [Record.stepPairOne]

/-- **The value of a chain of one letter follows its transport**: a chain of letters of `D⁺` from a letter with a
typed letter joins its two ends with the value `Record.stepsVal` of its steps. -/
theorem pairChainOK_steps [RT.PrincipalReaders] (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K)
    (hn0 : 0 < Cat.n0 r.program) (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (y : List (Fin d)) :
    ∀ (steps : List (FlowStep × Bool)) (x x' : ℕ × ℕ),
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x steps x' →
      (∃ a, LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x a) →
      PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y x x'
        (listHom hτ.act hτ.mul (Record.stepsVal Cat K TL hτ code r y steps)) := by
  have hin : ∀ s, inPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (inLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  have hout : ∀ s, outPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (outLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  have hone : ∀ (st : FlowStep) (x z : ℕ × ℕ),
      StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st x z →
      PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y x z
        (listHom hτ.act hτ.mul (Record.stepPairOne Cat K TL hτ code r y (st, true))) := by
    intro st x z hs
    cases st with
    | band i k =>
        have := pairChainOK_bandOne Cat K TL hτ code (plusPasses (Record.tws Cat K r)) r htyp y hs
        simpa [Record.stepPairOne] using this
    | cross o j => exact pairChainOK_crossOne Cat K TL hτ code htr r hcov hn0 y hs
    | read o =>
        have := pairChainOK_readOne (Cat := Cat) (K := K) (TL := TL) (code := code)
          (passes := plusPasses (Record.tws Cat K r)) (act := act) r y hs
        simpa [Record.stepPairOne] using this
  intro steps
  induction steps with
  | nil =>
      intro x x' h ha
      have e : x = x' := h
      subst e
      obtain ⟨a, ha⟩ := ha
      simpa [Record.stepsVal] using PairChainOK.refl code act (plusPasses (Record.tws Cat K r)) 1 _ y ha
  | cons st rest ih =>
      intro x x' h ha
      obtain ⟨st, dir⟩ := st
      cases dir with
      | true =>
          obtain ⟨z, hz, hr⟩ := h
          have h1 := hone st x z hz
          have h1c := h1
          obtain ⟨-, -, -, a', -, ha', -, -⟩ := h1c
          have h2 := ih z x' hr ⟨a', ha'⟩
          have := h1.trans code act (plusPasses (Record.tws Cat K r)) hin hout hσ hdualL hds h2
          simp only [Record.stepsVal, map_mul]
          exact this
      | false =>
          obtain ⟨z, hz, hr⟩ := h
          have h1 := (hone st z x hz).symm
          have h1c := h1
          obtain ⟨-, -, -, a', -, ha', -, -⟩ := h1c
          have h2 := ih z x' hr ⟨a', ha'⟩
          have := h1.trans code act (plusPasses (Record.tws Cat K r)) hin hout hσ hdualL hds h2
          simp only [Record.stepsVal, map_mul, stepPairOne_false, map_inv]
          exact this

/-! ## Chains with ribbon edges -/

/-- **A chain from the start of a run** in the expression `c`, from the letter `x` to the letter `x'`: its steps of
letters join consecutive letters (as `LetterChainOK`), its ribbon edges join the letter `p` of the two ends of the
ribbon of a flattened node of positive length. -/
def Record.StartChainOK (r : Record) (c : CExpr P.R.signature) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) :
    ℕ × ℕ → List StartStep → ℕ × ℕ → Prop
  | x, [], x' => x = x'
  | x, .step st true :: rest, x' => ∃ z, StepJoins (Record.tws Cat K r) passes c st x z ∧
      Record.StartChainOK r c passes z rest x'
  | x, .step st false :: rest, x' => ∃ z, StepJoins (Record.tws Cat K r) passes c st z x ∧
      Record.StartChainOK r c passes z rest x'
  | x, .ribbon X p true :: rest, x' => ∃ C, X < Cat.n0 r.program ∧ p < Record.flen Cat K r X ∧
      Record.chainOfF Cat K r X = some C ∧ x = blockLetter (Record.tws Cat K r) X C.2.1 p ∧
      Record.StartChainOK r c passes (blockLetter (Record.tws Cat K r) X C.2.2 p) rest x'
  | x, .ribbon X p false :: rest, x' => ∃ C, X < Cat.n0 r.program ∧ p < Record.flen Cat K r X ∧
      Record.chainOfF Cat K r X = some C ∧ x = blockLetter (Record.tws Cat K r) X C.2.2 p ∧
      Record.StartChainOK r c passes (blockLetter (Record.tws Cat K r) X C.2.1 p) rest x'
  | x, .read o :: rest, x' =>
      (∃ a, (o, CExpr.read a) ∈ leavesFrom c 0 ∨ (o, CExpr.select [a]) ∈ freeSelects c 0) ∧ x = (o, 1) ∧
      Record.StartChainOK r c passes (o, 0) rest x'

/-- **The value of a chain from the start of a run**: the product of the values of its steps (the value of the ribbon
at a ribbon edge, inverted backwards), the first applied first. -/
def Record.startVal (r : Record) (y : List (Fin d)) : List StartStep → RT.Perms ⋊[actHom hτ.act hτ.mul] G
  | [] => 1
  | .step st dir :: rest => Record.startVal r y rest * Record.stepPairOne Cat K TL hτ code r y (st, dir)
  | .ribbon X _ dir :: rest => Record.startVal r y rest *
      (if dir then Record.ribbonValD Cat K TL hτ code r y X else (Record.ribbonValD Cat K TL hτ code r y X)⁻¹)
  | .read _ :: rest => Record.startVal r y rest

end SymPlGH.Paper.Section14Record
