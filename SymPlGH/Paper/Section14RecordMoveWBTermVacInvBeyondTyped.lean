module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvJuxtTyped

/-!
# The unshaded bigon on records: the content of the face beyond has its items (Theorem 14.10, `The content`)

Through the rotation by `Y₁`, the juxtaposition with `β_N` and the rotation by `Y₂`, a content and its map with the
target items `T₁ T₂` (`T₁` spelling the strings of `Y₁`, `T₂` those of `Y₂`) get the target items `T₁ pA T₂`, and the
record stays well typed, typechecked and backward (`vacBeyond_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The global invariants of the expressions after appended nodes with their items.** -/
theorem vac_global_extend {s R : Record} {D : List ENode} (hO : OldExprs K s) (hT : s.ExprTyped K)
    (hBk : s.ExprsBackward) (hext : s.Extends R) (he : R.exprs = s.exprs ++ D)
    (hty : ∀ k (hk : k < D.length), VTyped R.program (R.exprLegs K (s.exprs.length + k))
      (nodeValue K R (s.exprs.length + k)))
    (htf : R.ExprTypedFrom K s.exprs.length) (hbk : ∀ k (hk : k < D.length), ∀ c ∈ D[k].refs, c < s.exprs.length + k)
    (hP : VacProg R) :
    OldExprs K R ∧ R.ExprTyped K ∧ R.ExprsBackward := by
  have hl : R.exprs.length = s.exprs.length + D.length := by rw [he, List.length_append]
  refine ⟨⟨hP.1, hP.2, wellTyped_extend hO hext fun i h₁ h₂ => ?_, hO.detached⟩,
    exprTyped_extend_of hO hext hT hBk htf, exprsBackward_extend hext hBk fun i hi hle c hc => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, i = s.exprs.length + k := ⟨i - s.exprs.length, by omega⟩
    exact hty k (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, i = s.exprs.length + k := ⟨i - s.exprs.length, by omega⟩
    have e : R.exprs[s.exprs.length + k] = D[k]'(by omega) := by
      rw [List.getElem_of_eq he, List.getElem_append_right (by omega)]; simp
    rw [e] at hc
    exact hbk k (by omega) c hc

/-- **The rotation keeps the items** (trivially for empty items). -/
theorem vacRot_step_typed (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (r₀ : Record) (Y : List RItem) (rf : Record × BVForm)
    (hO : OldExprs K rf.1) (hT : rf.1.ExprTyped K) (hBk : rf.1.ExprsBackward)
    (hf : rf.1.FormSoundAt K Kt rf.2) (hR : OptBank bank true rf.2.right) (hL : OptBank bank false rf.2.left)
    (hYn : ∀ it ∈ Y, it.node < rf.1.program.length ∧ rf.1.program.word it.node = r₀.program.word it.node)
    (hYne : ∀ it ∈ Y, r₀.itemWord it ≠ []) (hon : MagicBlocks.OnWord letters (Y.flatMap r₀.itemWord))
    {R : Word} (hv : (nodeValue K rf.1 rf.2.node).tgt = Y.flatMap r₀.itemWord ++ R)
    (hJ : (nodeValue K rf.1 rf.2.map).tgt = Y.flatMap r₀.itemWord ++ R) (hg : Gen (nodeValue K rf.1 rf.2.map))
    {S T₁ T₂ : List Item} (hc : rf.1.exprLegs K rf.2.node = some ([], T₁ ++ T₂))
    (hm : rf.1.exprLegs K rf.2.map = some (S, T₁ ++ T₂))
    (hw : itemsWord rf.1.program T₁ = Y.flatMap r₀.itemWord) (hne : ∀ it ∈ T₁, it.word rf.1.program ≠ []) :
    OldExprs K (vacRotStep ops r₀ Y rf).1 ∧ (vacRotStep ops r₀ Y rf).1.ExprTyped K ∧
      (vacRotStep ops r₀ Y rf).1.ExprsBackward ∧
      (vacRotStep ops r₀ Y rf).1.exprLegs K (vacRotStep ops r₀ Y rf).2.node = some ([], T₂ ++ T₁) ∧
      ∃ S', (vacRotStep ops r₀ Y rf).1.exprLegs K (vacRotStep ops r₀ Y rf).2.map = some (S', T₂ ++ T₁) := by
  by_cases hY : Y = []
  · subst hY
    have e : vacRotStep ops r₀ [] rf = rf := by simp [vacRotStep]
    have hT₁ : T₁ = [] := by
      cases T₁ with
      | nil => rfl
      | cons it T₁ =>
        exfalso
        simp only [List.flatMap_nil] at hw
        exact hne it List.mem_cons_self (by
          have : (itemsWord rf.1.program (it :: T₁)).length = 0 := by rw [hw]; rfl
          simp only [itemsWord, List.flatMap_cons, List.length_append] at this
          exact List.length_eq_zero_iff.mp (by omega))
    subst hT₁
    rw [e]
    exact ⟨hO, hT, hBk, by simpa using hc, ⟨S, by simpa using hm⟩⟩
  · obtain ⟨a₁, -, -, -, -, -, -, a₈, a₉, -, -⟩ := vacRotStep_sound' (R := R) hK hdim PL ops M hbl r₀ Y
      ⟨hO.backward, hO.below⟩ hf hR hL hYn hon hv hJ hg
    have hYne' : Y.flatMap r₀.itemWord ≠ [] := by
      obtain ⟨it, Y', rfl⟩ := List.exists_cons_of_ne_nil hY
      simp only [List.flatMap_cons]; intro h; exact hYne it List.mem_cons_self (List.append_eq_nil_iff.mp h).1
    obtain ⟨t₁, t₂, t₃, t₄⟩ := vacRot_typed ops hrot M r₀ hY rf hO hf hR hL hYn hYne' hon hc hm hw hne hT hBk
    have hch := vacChain_rot ops r₀ hY rf hf.1 hf.2.1
    have hbk := exprsBackward_extend a₉ hBk fun i hi hle c hc' => by
      obtain ⟨k, rfl⟩ : ∃ k, i = rf.1.exprs.length + k := ⟨i - rf.1.exprs.length, by omega⟩
      have hl : (vacRotStep ops r₀ Y rf).1.exprs.length = rf.1.exprs.length + 5 := by
        rw [hch.exprs, List.length_append]; rfl
      have e : (vacRotStep ops r₀ Y rf).1.exprs[rf.1.exprs.length + k] =
          (rotateNodes ops (rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1) rf.2
            (dualChain r₀ rf.1.program.length Y).2 (itemsLetters' r₀ Y))[k]'(by
              show k < 5; omega) := by
        rw [List.getElem_of_eq hch.exprs, List.getElem_append_right (by omega)]; simp
      rw [e] at hc'
      exact hch.backward k (by show k < 5; omega) c hc'
    exact ⟨⟨a₈.1, a₈.2, t₁, hK⟩, t₄, hbk, t₂, t₃⟩

theorem items_inProgram_of_legs {r : Record} (hT : r.WellTyped K) {i : ℕ} (hi : i < r.exprs.length)
    {S T : List Item} (h : r.exprLegs K i = some (S, T)) : ∀ it ∈ T, it.InProgram r.program := by
  obtain ⟨src, tgt, e, -, -, hon⟩ := hT i hi
  rw [h] at e; cases e
  exact fun it hit => hon it (List.mem_append_right _ hit)

/-- **The content of the face beyond keeps its items**: from `T₁ T₂` to `T₁ pA T₂`. -/
theorem vacBeyond_typed (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (r₀ : Record) (Y₁ Y₂ : List RItem) {N pA : ℕ}
    {r : Record} {fm : BVForm} (hO : OldExprs K r) (hT : r.ExprTyped K) (hBk : r.ExprsBackward)
    (hf : r.FormSoundAt K Kt fm) (hR : OptBank bank true fm.right)
    (hL : OptBank bank false fm.left) (hN : bank false N) (hpA : pA < r.program.length)
    (hpw : r.program.word pA = [K.wire N])
    (hYn : ∀ it ∈ Y₁ ++ Y₂, it.node < r.program.length ∧ r.program.word it.node = r₀.program.word it.node)
    (hYne : ∀ it ∈ Y₁ ++ Y₂, r₀.itemWord it ≠ [])
    (hon₁ : MagicBlocks.OnWord letters (Y₁.flatMap r₀.itemWord))
    (hon₂ : MagicBlocks.OnWord letters (Y₂.flatMap r₀.itemWord))
    (hv : (nodeValue K r fm.node).tgt = Y₁.flatMap r₀.itemWord ++ Y₂.flatMap r₀.itemWord)
    (hJ : (nodeValue K r fm.map).tgt = Y₁.flatMap r₀.itemWord ++ Y₂.flatMap r₀.itemWord)
    (hg : Gen (nodeValue K r fm.map)) {S T₁ T₂ : List Item} (hc : r.exprLegs K fm.node = some ([], T₁ ++ T₂))
    (hm : r.exprLegs K fm.map = some (S, T₁ ++ T₂)) (hw₁ : itemsWord r.program T₁ = Y₁.flatMap r₀.itemWord)
    (hw₂ : itemsWord r.program T₂ = Y₂.flatMap r₀.itemWord) (hne : ∀ it ∈ T₁ ++ T₂, it.word r.program ≠ []) :
    let rf := vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))
    OldExprs K rf.1 ∧ rf.1.ExprTyped K ∧ rf.1.ExprsBackward ∧
      rf.1.exprLegs K rf.2.node = some ([], T₁ ++ [Item.node pA false] ++ T₂) ∧
      ∃ S', rf.1.exprLegs K rf.2.map = some (S', T₁ ++ [Item.node pA false] ++ T₂) := by
  intro rf
  have hT₂on : ∀ it ∈ T₁ ++ T₂, it.InProgram r.program := items_inProgram_of_legs hO.typed hf.1 hc
  -- the first rotation
  obtain ⟨a₁, -, a₃, a₄, a₅, a₆, a₇, a₈, a₉, -, -⟩ := vacRotStep_sound' (R := Y₂.flatMap r₀.itemWord) hK hdim PL ops M
    hbl r₀ Y₁ (rf := (r, fm)) ⟨hO.backward, hO.below⟩ hf hR hL (fun it hit => hYn it (List.mem_append_left _ hit))
    hon₁ hv hJ hg
  obtain ⟨x₁, x₂, x₃, x₄, ⟨S₁, x₅⟩⟩ := vacRot_step_typed (R := Y₂.flatMap r₀.itemWord) hK hdim PL ops hrot M hbl r₀ Y₁
    (r, fm) hO hT hBk hf hR hL (fun it hit => hYn it (List.mem_append_left _ hit))
    (fun it hit => hYne it (List.mem_append_left _ hit)) hon₁ hv hJ hg hc hm hw₁
    (fun it hit => hne it (List.mem_append_left _ hit))
  set rf₁ := vacRotStep ops r₀ Y₁ (r, fm) with hrf₁
  -- the juxtaposition
  have hpA₁ : pA < rf₁.1.program.length := lt_of_lt_of_le hpA a₉.programLength_le
  have hpw₁ : rf₁.1.program.word pA = [K.wire N] := by rw [a₉.word pA hpA, hpw]
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := vacJuxtStep_sound hK hdim ops M hbl (rf := rf₁) a₈ a₁ a₃ a₄ hN hpA₁ hpw₁
    (by rw [a₅, a₆]) a₇
  obtain ⟨y₁, y₂, y₃, ⟨S₂, y₄⟩⟩ := vacJuxt_typed ops rf₁ x₁ a₁ a₃ a₄ hpA₁ hpw₁ x₄ x₅
  obtain ⟨he₂, -, -, -, -⟩ := vacJuxtStep_eq ops N pA rf₁
  have hch₂ := vacChain_juxt ops N pA rf₁ a₁.1 a₁.2.1
  set rf₂ := vacJuxtStep ops N pA rf₁ with hrf₂
  obtain ⟨g₁, g₂, g₃⟩ := vac_global_extend x₁ x₂ x₃ b₈ he₂ (fun k hk => y₁ k hk) y₂ (fun k hk => hch₂.backward k hk) b₇
  obtain ⟨-, -, -, -, h2⟩ := vacJuxtStep_eq ops N pA rf₁
  have e₆ : rf₂.2.node = rf₁.1.exprs.length + 6 := by rw [h2]
  have e₅ : rf₂.2.map = rf₁.1.exprs.length + 5 := by rw [h2]
  have hv₂ : (nodeValue K rf₂.1 rf₂.2.node).tgt =
      Y₂.flatMap r₀.itemWord ++ (Y₁.flatMap r₀.itemWord ++ [K.wire N]) := by
    rw [b₂]
    show (nodeValue K rf₁.1 rf₁.2.node).tgt ++ [K.wire N] = _
    rw [a₅, List.append_assoc]
  have hJ₂ : (nodeValue K rf₂.1 rf₂.2.map).tgt =
      Y₂.flatMap r₀.itemWord ++ (Y₁.flatMap r₀.itemWord ++ [K.wire N]) := by rw [← b₅, hv₂]
  have ext₂ : r.Extends rf₂.1 := a₉.vacTrans b₈
  have hYn₂ : ∀ it ∈ Y₂, it.node < rf₂.1.program.length ∧ rf₂.1.program.word it.node = r₀.program.word it.node := by
    intro it hit
    obtain ⟨h₁, h₂⟩ := hYn it (List.mem_append_right _ hit)
    exact ⟨lt_of_lt_of_le h₁ ext₂.programLength_le, by rw [ext₂.word _ h₁, h₂]⟩
  obtain ⟨more, hmore⟩ := ext₂.program
  have hw₂' : itemsWord rf₂.1.program T₂ = Y₂.flatMap r₀.itemWord := by
    rw [hmore, itemsWord_append_prog _ _ _ fun it hit => hT₂on it (List.mem_append_right _ hit), hw₂]
  have hne₂ : ∀ it ∈ T₂, it.word rf₂.1.program ≠ [] := fun it hit => by
    rw [hmore, Item.word_append _ _ _ (hT₂on it (List.mem_append_right _ hit))]
    exact hne it (List.mem_append_right _ hit)
  obtain ⟨z₁, z₂, z₃, z₄, ⟨S₃, z₅⟩⟩ := vacRot_step_typed (R := Y₁.flatMap r₀.itemWord ++ [K.wire N]) hK hdim PL ops
    hrot M hbl r₀ Y₂ rf₂ g₁ g₂ g₃ b₁ b₃ b₄ hYn₂ (fun it hit => hYne it (List.mem_append_right _ hit)) hon₂ hv₂ hJ₂ b₆
    (T₁ := T₂) (T₂ := T₁ ++ [Item.node pA false]) (by rw [e₆, y₃, List.append_assoc])
    (by rw [e₅, y₄, List.append_assoc]) hw₂' hne₂
  refine ⟨z₁, z₂, z₃, by rw [z₄], ⟨S₃, by rw [z₅]⟩⟩

end SymPlGH.Paper.Section14Record
