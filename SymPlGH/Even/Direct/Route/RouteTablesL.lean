module

public import SymPlGH.Even.Direct.Route.RouteLiftedNodeInputs
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandAgree
public import SymPlGH.Even.Direct.RouteCore.RouteCoreFlows
public import SymPlGH.Even.Direct.Route.RouteNodesL

/-!
# The links of the tables at the lifts from the typed datum

Lemma 14.34 (the clause of the tables in the agreement along the strands), read in the labelled frame
of Lemma 14.24: a table entry off the strips is untwisted (`d_f = 1`), so at a right lift it
is read through its typed image.

A table whose untwisted entry has a typed image with the links of the table at every right lift satisfies its links at
every lift (`LiftedLetters.tableAgreeL_of_entryLinks`): at a reading at a lift the labels read from the slots are the
labels whose typed labels the typed image reads from the slots, the output at the lift is carried to the output of the
typed image on the typed selected word of the input (`outSel_typedImage`), and the values of the origins are those of
the typed image (`LiftedLetters.val_selWord`). So a node expression whose table nodes have such entries satisfies the
links of its tables at every lift (`LiftedLetters.tablesOKL_of_entryLinks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter dualLetter portWordAt PosSrc TabSrcOK
  EntryLinks EntrySrcOK val_eq_valE nTurns_table_of readSlots_typedImage)

namespace LiftedLetters

section TableLinksL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (isStrip : ℕ → Bool)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carriesT : Fin RT.signature.coupons → Bool)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- The value of an origin at a table on a selected word is its value on the typed selected word at any lift. -/
theorem val_selWord (l : H) (τ : List (Fin d)) (σ : TSel R₀.readerCount) :
    ∀ o : PosSrc, o.val [] τ σ = o.val [] τ (T.selWord R₀.readerCount hreaders σ l)
  | .inp j => by
      show R₀.posOf σ j = RT.posOf (T.selWord R₀.readerCount hreaders σ l) j
      rw [T.posOf_selWord R₀.readerCount hreaders]
      rfl
  | .turn _ => rfl
  | .var _ => rfl
  | .occOut => rfl

/-- **A table satisfies its links at every lift** when its entry, untwisted and off the strips, has a typed image with
the links of the table at every right lift (Lemmas 14.24 and 14.34), read at the labels of the slots. -/
theorem tableAgreeL_of_entryLinks
    (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
      couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
        T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
    {l : ℕ} {s t : ℕ × Bool} (hs : isStrip l = false)
    {e : OExpr R₀.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) (hU : Expr.Untwisted T.σ e)
    (hEL : ∀ ρ : H, EntryLinks laws couponOutT carriesT (typedImage I ρ e hU) (tabOrig l s t) (tabSteps l s t)) :
    TableAgreeL X ws letterCup (d := d) (T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT)
      (T.liftTabF I laws hreaders X ws couponOutL) tabOrig tabSteps l s t := by
  have hT : nTurns X ws letterCup (.table l s t) = (readSlots e).length := nTurns_table_of he
  obtain ⟨hlen, hsrc, hstep, -⟩ := hEL 1
  have hok : ∀ o, EntrySrcOK (typedImage I 1 e hU) o → TabSrcOK X ws letterCup l s t o := fun o ho => by
    cases o with
    | inp j =>
        show j < (portWordAt ws s).length
        have h : j < (T.word ((portWordAt ws s).map X.letterOf)
            (leftLift T.σ ((portWordAt ws s).map X.letterOf) 1)).length := ho
        rwa [T.length_word, List.length_map] at h
    | turn i =>
        show i < nTurns X ws letterCup (.table l s t)
        rw [hT, ← readSlots_typedImage I 1 e hU]
        exact ho
    | var _ => exact ho.elim
    | occOut => trivial
  refine ⟨⟨by rw [hlen, T.length_word, List.length_map], fun o ho => hok o (hsrc o ho),
    fun p hp => ⟨hok _ (hstep p hp).1, hok _ (hstep p hp).2.1⟩⟩, ?_⟩
  intro ρ τ τ' σ σ' hσ hσ' _ _ hc hc'
  set lu := leftLift T.σ ((portWordAt ws s).map X.letterOf) ρ with hlu
  -- the labels read from the slots at a reading
  have read : ∀ (τ₀ : List (Fin d)) (σ₀ : TSel R₀.readerCount),
      T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT l s t ρ τ₀ σ₀ →
      ∃ ℓ, T.liftTabF I laws hreaders X ws couponOutL l s t ρ τ₀ σ₀ =
          T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ σ₀ ∧
        slotLabels (laws := laws) (typedImage I ρ e hU) τ₀ = some (typedLabel I R₀.readerCount hreaders ρ e hU ℓ) ∧
        ExprCompat laws couponOutT carriesT (typedImage I ρ e hU) (typedLabel I R₀.readerCount hreaders ρ e hU ℓ)
          (T.selWord R₀.readerCount hreaders σ₀ lu) := by
    intro τ₀ σ₀ hc₀
    unfold liftTabC liftEntryC at hc₀
    simp only [hs, Bool.false_eq_true, ↓reduceIte, he, hU, ↓reduceDIte] at hc₀
    cases hsl : T.liftSlotLabels I laws hreaders ρ e hU τ₀ with
    | none => simp only [hsl] at hc₀
    | some ℓ =>
        simp only [hsl] at hc₀
        refine ⟨ℓ, by unfold liftTabF liftEntryF; simp only [he, hU, ↓reduceDIte, hsl], ?_, hc₀⟩
        unfold liftSlotLabels at hsl
        obtain ⟨ℓT, hℓT, hTe⟩ := Option.map_eq_some_iff.mp hsl
        rw [hℓT, ← hTe]
        exact congrArg some ((typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).apply_symm_apply ℓT).symm
  obtain ⟨ℓ, hF, hℓ, hEc⟩ := read τ σ hc
  obtain ⟨ℓ', hF', hℓ', hEc'⟩ := read τ' σ' hc'
  obtain ⟨hcn, hrv⟩ := slotLabels_spec hℓ
  obtain ⟨hcn', hrv'⟩ := slotLabels_spec hℓ'
  have hσT := T.letters_selWord R₀.readerCount hreaders σ lu hσ
  have hσT' := T.letters_selWord R₀.readerCount hreaders σ' lu hσ'
  obtain ⟨-, -, -, HL⟩ := hEL ρ
  obtain ⟨Ho, Hs⟩ := HL _ _ hσT hcn hEc
  obtain ⟨Ho', Hs'⟩ := HL _ _ hσT' hcn' hEc'
  -- the positions of the output at the lift are those of the typed image
  have hpos : ∀ (σ₀ : TSel R₀.readerCount) (ℓ₀ : Expr.Labels RT.Perms R₀.readerCount e),
      TSel.letters σ₀ = (portWordAt ws s).map X.letterOf → ∀ k,
      R₀.posOf (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ₀ σ₀) k =
        RT.posOf (outSel couponOutT (typedImage I ρ e hU) (typedLabel I R₀.readerCount hreaders ρ e hU ℓ₀)
          (T.selWord R₀.readerCount hreaders σ₀ lu)) k := by
    intro σ₀ ℓ₀ hσ₀ k
    rw [T.outSel_typedImage R₀.readerCount hreaders I couponOutT couponOutL hco couponLettersL ρ e hU ℓ₀ σ₀ hσ₀,
      T.posOf_selWord R₀.readerCount hreaders]
    rfl
  have hk : ∀ k, k < (portWordAt ws t).length → k < (T.word ((portWordAt ws t).map X.letterOf)
      (leftLift T.σ ((portWordAt ws t).map X.letterOf) ρ)).length := fun k hk => by
    rwa [T.length_word, List.length_map]
  rw [hF, hF']
  refine ⟨T.letters_outSelL couponLettersL ρ e ℓ σ hσ, T.letters_outSelL couponLettersL ρ e ℓ' σ' hσ', ?_, ?_, ?_⟩
  · intro k hk' ha
    rw [hpos σ ℓ hσ k, hpos σ' ℓ' hσ' k, Ho k (hk k hk') ha.1, Ho' k (hk k hk') ha.1, hrv, hrv', ← val_eq_valE,
      ← val_eq_valE, ← val_selWord T hreaders lu τ σ, ← val_selWord T hreaders lu τ' σ']
    exact ha.2
  · intro k hk' hne heq
    refine ⟨hne, ?_⟩
    rw [val_selWord T hreaders lu τ σ, val_selWord T hreaders lu τ' σ', val_eq_valE, val_eq_valE, ← hrv, ← hrv',
      ← Ho k (hk k hk') hne, ← Ho' k (hk k hk') hne, ← hpos σ ℓ hσ k, ← hpos σ' ℓ' hσ' k]
    exact heq
  · intro p hp
    obtain ⟨-, -, h₁, h₂⟩ := hstep p hp
    have e1 : p.1.val [] τ σ = p.2.val [] τ σ := by
      rw [val_selWord T hreaders lu τ σ p.1, val_selWord T hreaders lu τ σ p.2, val_eq_valE, val_eq_valE, ← hrv]
      exact Hs p hp
    have e2 : p.1.val [] τ' σ' = p.2.val [] τ' σ' := by
      rw [val_selWord T hreaders lu τ' σ' p.1, val_selWord T hreaders lu τ' σ' p.2, val_eq_valE, val_eq_valE, ← hrv']
      exact Hs' p hp
    unfold PosSrc.Agree
    rw [e1, e2]
    exact ⟨fun h => ⟨h₂, h.2⟩, fun h => ⟨h₁, h.2⟩⟩

/-- **The tables of a node expression satisfy their links at every lift** when every table node has an entry,
untwisted and off the strips, whose typed image has the links of the table at every right lift
(Lemmas 14.24 and 14.34). -/
theorem tablesOKL_of_entryLinks
    (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
      couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
        T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
    (c : CExpr R₀.signature)
    (hc : ∀ x ∈ CExpr.tableNodesT c, isStrip x.1 = false ∧ ∃ (e : OExpr R₀.signature
      ((portWordAt ws x.2.1).map X.letterOf) ((portWordAt ws x.2.2).map X.letterOf))
      (_ : X.table x.1 (portWordAt ws x.2.1) (portWordAt ws x.2.2) = some e) (hU : Expr.Untwisted T.σ e),
      ∀ ρ : H, EntryLinks laws couponOutT carriesT (typedImage I ρ e hU) (tabOrig x.1 x.2.1 x.2.2)
        (tabSteps x.1 x.2.1 x.2.2)) :
    TablesOKL X ws letterCup (d := d) (T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT)
      (T.liftTabF I laws hreaders X ws couponOutL) tabOrig tabSteps c :=
  (SymPlGH.Record.Direct.tablesOKL_iff X ws letterCup _ _ tabOrig tabSteps c).mpr fun x hx => by
    obtain ⟨hs, e, he, hU, hEL⟩ := hc x hx
    exact T.tableAgreeL_of_entryLinks I laws hreaders X ws letterCup isStrip couponOutT carriesT couponOutL tabOrig
      tabSteps hco couponLettersL hs he hU hEL

end TableLinksL

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
