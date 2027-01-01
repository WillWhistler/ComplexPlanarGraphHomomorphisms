module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapAt
public import SymPlGH.Paper.Section14DiscBitsComp
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripShape
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds

/-!
# Discs of cups with listed strings (Section 14.10, Lemma 14.47)

A disc made of cups (the bend of a string with cups placed in allowed places of its front) consists of bends, wraps of
the string of a bend around such a disc, and constructions (C1) of such discs without a local tensor. When the strings
of its bends are listed, its written-out part has no source letters, no variables, no local tensors and output
permutation one, and its target has the length of its front.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section Shape
variable {W A : Type} (K : Kinds W A)

mutual
/-- **The shape of a disc made of cups**: bends, wraps of the string of a bend around a disc of the same shape, and
constructions (C1) of such discs without a local tensor and without legs. -/
inductive Disc.CupLike : Disc W A → Prop
  | loc (p : List W) {b : Body W A} : Body.CupLike b → Disc.CupLike (.local p none b)
  | wrap (Y : List W) {d : Disc W A} : Disc.CupLike d → Disc.CupLike (.wrap [] Y (.ident Y) d)
  | bend (Y : List W) : Disc.CupLike (.bend Y)

/-- The shape of the body of a construction (C1) of discs made of cups. -/
inductive Body.CupLike : Body W A → Prop
  | nil : Body.CupLike .nil
  | disc {d : Disc W A} {r : Body W A} : Disc.CupLike d → Body.CupLike r → Body.CupLike (.disc d r)
end

mutual
/-- A cup placed in the front of a disc made of cups gives a disc made of cups. -/
theorem Disc.cupLike_insertCup : ∀ (Δ : Disc W A) (n : ℕ) (X : List W), Δ.CupLike →
    (Δ.insertCup K n X).CupLike
  | .local p lam b, n, X, h => by
      cases h with
      | loc _ hb =>
        rw [Disc.insertCup]
        split_ifs
        · exact .loc _ (.disc (.bend X) (.disc (.loc _ hb) .nil))
        · exact .loc _ (.disc (.loc _ hb) (.disc (.bend X) .nil))
        · exact .loc _ (Body.cupLike_insertCup b n X hb)
  | .wrap p Y chi d, n, X, h => by
      cases h with
      | wrap _ hd =>
        rw [Disc.insertCup]
        split_ifs
        · exact .loc _ (.disc (.bend X) (.disc (.wrap _ hd) .nil))
        · exact .loc _ (.disc (.wrap _ hd) (.disc (.bend X) .nil))
        · exact .wrap _ (Disc.cupLike_insertCup d _ X hd)
  | .bend Y, n, X, _ => by
      rw [Disc.insertCup]
      split_ifs
      · exact .loc _ (.disc (.bend X) (.disc (.bend Y) .nil))
      · exact .loc _ (.disc (.bend Y) (.disc (.bend X) .nil))
      · exact .wrap _ (.bend X)
  | .pairing _ _ _ _ _, _, _, h => by cases h
  | .bendFront _ _ _, _, _, h => by cases h

theorem Body.cupLike_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), b.CupLike →
    (b.insertCup K n X).CupLike
  | .nil, _, X, _ => by rw [Body.insertCup]; exact .disc (.bend X) .nil
  | .disc d r, n, X, h => by
      cases h with
      | disc hd hr =>
        rw [Body.insertCup]
        split_ifs
        · exact .disc (Disc.cupLike_insertCup d n X hd) hr
        · exact .disc hd (Body.cupLike_insertCup r _ X hr)
  | .leg _ _, _, _, h => by cases h
end

theorem DiscInsAt.cupLike {d F : Disc W A} {σ : ℕ → ℕ} (hi : DiscInsAt K d F σ) (hd : d.CupLike) : F.CupLike := by
  induction hi with
  | refl => exact hd
  | cup n X _ _ _ _ ih => exact Disc.cupLike_insertCup K _ n X ih

/-- **A disc made of cups has the shape of discs made of cups.** -/
theorem CupImg.cupLike {C : Disc W A} (hC : CupImg K C) : C.CupLike := by
  obtain ⟨X, τ, hi⟩ := hC
  exact hi.cupLike K (.bend X)

mutual
/-- The parts of a disc made of cups are cups of strings of its front. -/
theorem Disc.CupLike.parts : ∀ {Δ : Disc W A}, Δ.CupLike →
    ∀ a ∈ (Δ.term K).parts, ∃ Y, a = K.cup Y ∧ ∀ w ∈ Y, w ∈ Δ.front K
  | _, .loc _ hb, a, ha => by
      obtain ⟨Y, rfl, hY⟩ := Body.CupLike.parts hb a (by simpa only [Disc.term] using ha)
      exact ⟨Y, rfl, fun w hw => by simpa only [Disc.front] using hY w hw⟩
  | _, .wrap Y hd, a, ha => by
      simp only [Disc.term, Term.parts, List.nil_append, List.append_nil, List.mem_append,
        List.mem_singleton] at ha
      rcases ha with rfl | ha
      · exact ⟨Y, rfl, fun w hw => by simp only [Disc.front, List.mem_append]; exact .inl hw⟩
      · obtain ⟨Z, rfl, hZ⟩ := Disc.CupLike.parts hd a ha
        exact ⟨Z, rfl, fun w hw => by simp only [Disc.front, List.mem_append]; exact .inr (.inl (hZ w hw))⟩
  | _, .bend Y, a, ha => by
      simp only [Disc.term, Term.parts, List.mem_singleton] at ha
      subst ha
      exact ⟨Y, rfl, fun w hw => by simp only [Disc.front, List.mem_append]; exact .inl hw⟩

theorem Body.CupLike.parts : ∀ {b : Body W A}, b.CupLike →
    ∀ a ∈ (b.term K).parts, ∃ Y, a = K.cup Y ∧ ∀ w ∈ Y, w ∈ b.front K
  | _, .nil, a, ha => by simp [Body.term, Term.parts] at ha
  | _, .disc hd hr, a, ha => by
      simp only [Body.term, Term.parts, List.mem_append] at ha
      rcases ha with ha | ha
      · obtain ⟨Y, rfl, hY⟩ := Disc.CupLike.parts hd a ha
        exact ⟨Y, rfl, fun w hw => by simp only [Body.front, List.mem_append]; exact .inl (hY w hw)⟩
      · obtain ⟨Y, rfl, hY⟩ := Body.CupLike.parts hr a ha
        exact ⟨Y, rfl, fun w hw => by simp only [Body.front, List.mem_append]; exact .inr (hY w hw)⟩
end

mutual
/-- The identities of a disc made of cups are on the empty string, or on the string of one of its cups or its dual. -/
theorem Disc.CupLike.idents : ∀ {Δ : Disc W A}, Δ.CupLike →
    ∀ w ∈ (Δ.term K).idents, w = [] ∨ ∃ Y, K.cup Y ∈ (Δ.term K).parts ∧ (w = Y ∨ w = dualStr K Y)
  | _, .loc _ hb, w, hw => by
      simpa only [Disc.term] using Body.CupLike.idents hb w (by simpa only [Disc.term] using hw)
  | _, .wrap (d := e) Y hd, w, hw => by
      have hY : K.cup Y ∈ (Disc.term K (.wrap [] Y (.ident Y) e)).parts := by simp [Disc.term, Term.parts]
      have key : w = [] ∨ w = Y ∨ w = dualStr K Y ∨ w ∈ (e.term K).idents := by
        simp only [Disc.term, Term.idents, List.mem_append, List.mem_cons, List.not_mem_nil] at hw
        tauto
      rcases key with h | h | h | hw
      · exact .inl h
      · exact .inr ⟨Y, hY, .inl h⟩
      · exact .inr ⟨Y, hY, .inr h⟩
      · rcases Disc.CupLike.idents hd w hw with h | ⟨Z, hZ, h⟩
        · exact .inl h
        · refine .inr ⟨Z, ?_, h⟩
          simp only [Disc.term, Term.parts, List.mem_append]
          exact .inr (.inr (.inr (.inl hZ)))
  | _, .bend Y, w, hw => by simp [Disc.term, Term.idents] at hw

theorem Body.CupLike.idents : ∀ {b : Body W A}, b.CupLike →
    ∀ w ∈ (b.term K).idents, w = [] ∨ ∃ Y, K.cup Y ∈ (b.term K).parts ∧ (w = Y ∨ w = dualStr K Y)
  | _, .nil, w, hw => by simp [Body.term, Term.idents] at hw; exact .inl hw
  | _, .disc hd hr, w, hw => by
      simp only [Body.term, Term.idents, List.mem_append] at hw
      rcases hw with hw | hw
      · rcases Disc.CupLike.idents hd w hw with h | ⟨Z, hZ, h⟩
        · exact .inl h
        · exact .inr ⟨Z, by simp only [Body.term, Term.parts, List.mem_append]; exact .inl hZ, h⟩
      · rcases Body.CupLike.idents hr w hw with h | ⟨Z, hZ, h⟩
        · exact .inl h
        · exact .inr ⟨Z, by simp only [Body.term, Term.parts, List.mem_append]; exact .inr hZ, h⟩
end

mutual
/-- The target of a disc made of cups is its front. -/
theorem Disc.CupLike.tgt : ∀ {Δ : Disc W A}, Δ.CupLike → (Δ.term K).tgt K = Δ.front K
  | _, .loc _ hb => by simpa only [Disc.term, Disc.front] using Body.CupLike.tgt hb
  | _, .wrap Y hd => by simp only [Disc.term, Term.tgt, Disc.front, Disc.CupLike.tgt hd]
  | _, .bend Y => by simp only [Disc.term, Term.tgt, Disc.front, K.tgt_cup, dualStr]

theorem Body.CupLike.tgt : ∀ {b : Body W A}, b.CupLike → (b.term K).tgt K = b.front K
  | _, .nil => by simp only [Body.term, Term.tgt, Body.front]
  | _, .disc hd hr => by
      simp only [Body.term, Term.tgt, Body.front, Disc.CupLike.tgt hd, Body.CupLike.tgt hr]
end

end Shape

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws₀ : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {act : H → RT.Perms → RT.Perms}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws₀
local notation "𝐊" => plusKinds Cat ws₀
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝐅" δ:arg => flatten Cat ws₀ (Disc.term 𝐊 δ)

/-- A composite of listed cups and identities on listed strings has a target of the length of its target string, at
every starting leaf. -/
theorem runTgt_length_of_cups (t : Term Letter (Section14Composite.Piece P))
    (hp : ∀ a ∈ t.parts, ∃ Y, a = (𝐊).cup Y ∧ Cat.Listed Y) (hi : ∀ w ∈ t.idents, Cat.Listed w) (o : ℕ) :
    (runTgt 𝐖 (flatten Cat ws₀ t) o).length = (t.tgt 𝐊).length := by
  induction t generalizing o with
  | atom a =>
    obtain ⟨Y, rfl, hY⟩ := hp a (by simp [Term.parts])
    have h := (piecesLen_cup Cat ws₀ hY ((𝐊).cup Y) (by simp [Term.parts]) (by simp [plusKinds])).2
    rw [flatten, length_runTgt_shift _ o 0, h]
    rfl
  | ident w => exact bandIds_tgt Cat ws₀ w (hi w (by simp [Term.idents])) o
  | comp f g _ ihg =>
    exact ihg (fun a ha => hp a (by simp [Term.parts, ha])) (fun w hw => hi w (by simp [Term.idents, hw])) _
  | tensor f g ihf ihg =>
    rw [flatten, runTgt, List.length_append,
      ihf (fun a ha => hp a (by simp [Term.parts, ha])) (fun w hw => hi w (by simp [Term.idents, hw])),
      ihg (fun a ha => hp a (by simp [Term.parts, ha])) (fun w hw => hi w (by simp [Term.idents, hw])),
      Term.tgt, List.length_append]

/-- **A disc of cups whose bends are listed is blank, with a target of the length of its front.** -/
theorem cupImg_blank_len (code : RT.Perms ↪ Fin d)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {C : 𝔻} (hC : CupImg 𝐊 C) (hb : BendsListed Cat (C.term 𝐊)) :
    Blank T P.X 𝐖 (𝐅 C) ∧ ∀ o', (runTgt 𝐖 (𝐅 C) o').length = (C.front 𝐊).length := by
  have hL := hC.cupLike
  refine ⟨?_, fun o' => ?_⟩
  · obtain ⟨X, τ, hi⟩ := hC
    have ha := hi.forget.agree (code := code) hact hone hσ hb
    obtain ⟨hI, hO, hV, -⟩ := ins_cup_plain Cat ws₀ T hσ X
    have hv := ha.vars.symm.trans hV
    exact ⟨ha.input.symm.trans hI, ha.output.symm.trans hO, hv, occless_of_varKinds_nil hv⟩
  · have hlist : ∀ Y, (𝐊).cup Y ∈ (C.term 𝐊).parts → Cat.Listed Y := fun Y hY a ha =>
      hb _ hY rfl a (List.mem_append_left _ ha)
    rw [runTgt_length_of_cups _ ?_ ?_ o', hL.tgt]
    · intro a ha
      obtain ⟨Y, rfl, -⟩ := hL.parts 𝐊 a ha
      exact ⟨Y, rfl, hlist Y ha⟩
    · intro w hw
      rcases hL.idents 𝐊 w hw with h | ⟨Y, hY, h | h⟩
      · rw [h]; intro a ha; cases ha
      · rw [h]; exact hlist Y hY
      · rw [h, dualStr_eq]; exact PlusCatalogue.listed_dual.mpr (hlist Y hY)

/-- The bends of a disc of cups whose front is listed are listed. -/
theorem CupImg.bendsListed_of_front {C : 𝔻} (hC : CupImg 𝐊 C) (hf : Cat.Listed (C.front 𝐊)) :
    BendsListed Cat (C.term 𝐊) := by
  intro a ha _
  obtain ⟨Y, rfl, hY⟩ := hC.cupLike.parts 𝐊 a ha
  have hl : Cat.Listed Y := fun w hw => hf w (hY w hw)
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hl w hw
  · exact PlusCatalogue.listed_dual.mpr hl w hw

/-- **A disc of cups whose front is listed is blank, with a target of the length of its front.** -/
theorem cupImg_blank_len_of_front (code : RT.Perms ↪ Fin d)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {C : 𝔻} (hC : CupImg 𝐊 C) (hf : Cat.Listed (C.front 𝐊)) :
    Blank T P.X 𝐖 (𝐅 C) ∧ ∀ o', (runTgt 𝐖 (𝐅 C) o').length = (C.front 𝐊).length :=
  cupImg_blank_len code hact hone hσ hC (CupImg.bendsListed_of_front hC hf)

end SymPlGH.Paper.Section14Record
