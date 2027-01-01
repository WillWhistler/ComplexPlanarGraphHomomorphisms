module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintSite
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGood

/-!
# Colourings of the crossings with colours of a set (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

The colourings of the crossings of a colour letter with ports and of the identities of ports with every colour in a
set `P` of colours containing the empty colour (`PaintOK` with the property `fun _ C => P C`), when the colours given at
the ends lie in `P`: the inverse crossing (`paintOK_crossPinv_pal`), the crossing of the colour wire with one port from
its left (`paintOK_crossRightY_pal`), the identity of a string of ports (`paintOK_idPorts_pal`) and the crossing of a
colour letter from the right with a string of ports (`paintOK_crossLeftRev_pal`). A colouring with colours of one
property is one with colours of a weaker property (`paintOK_mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A letter `0` is read by no reader.** -/
theorem not_mem_varLetters_zero {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (vb o p v : ℕ), ((p, 0), v) ∉ varLetters c vb o
  | .comp f g, vb, o, p, v, h | .tensor f g, vb, o, p, v, h => by
      simp only [varLetters, List.mem_append] at h
      rcases h with h | h
      · exact not_mem_varLetters_zero f _ _ p v h
      · exact not_mem_varLetters_zero g _ _ p v h
  | .read _, vb, o, p, v, h => by simp [varLetters] at h
  | .select ls, vb, o, p, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, ⟨-, h2⟩, -⟩ := h
      omega
  | .occ _, _, _, _, _, h | .table _ _ _, _, _, _, _, h | .identity _, _, _, _, _, h | .cup _, _, _, _, _, h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h

/-- **A reader of an expression at a letter of a subterm is a reader of the subterm.** -/
theorem varLetters_local {n : ℕ} {S : CouponSignature n} {c e : CExpr S} {oE iE vbE : ℕ} (h : PosAt c e oE iE vbE) :
    ∀ (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters c 0 0 → oE ≤ x.1 → x.1 < oE + leafCount e →
      (x, v) ∈ varLetters e vbE oE := by
  induction h with
  | refl => exact fun x v hv _ _ => hv
  | @compL f g o i vb _ ih =>
      intro x v hv h1 h2
      have := ih x v hv h1 (by simp only [leafCount]; omega)
      simp only [varLetters, List.mem_append] at this
      rcases this with h | h
      · exact h
      · have := varLetters_bounds_gen g _ _ x v h; omega
  | @compR f g o i vb _ ih =>
      intro x v hv h1 h2
      have := ih x v hv (by omega) (by simp only [leafCount]; omega)
      simp only [varLetters, List.mem_append] at this
      rcases this with h | h
      · have := varLetters_bounds_gen f _ _ x v h; omega
      · exact h
  | @tens_l f g o i vb _ ih =>
      intro x v hv h1 h2
      have := ih x v hv h1 (by simp only [leafCount]; omega)
      simp only [varLetters, List.mem_append] at this
      rcases this with h | h
      · exact h
      · have := varLetters_bounds_gen g _ _ x v h; omega
  | @tens_r f g o i vb _ ih =>
      intro x v hv h1 h2
      have := ih x v hv (by omega) (by simp only [leafCount]; omega)
      simp only [varLetters, List.mem_append] at this
      rcases this with h | h
      · have := varLetters_bounds_gen f _ _ x v h; omega
      · exact h

section Mono

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {y : List (Fin d)}

/-- **A colouring with colours of one property is one with colours of a weaker property** on the letters of the
subterm. -/
theorem paintOK_mono {G G' : ℕ × ℕ → SiteColour → Prop} {ρ : H} {e : CExpr R₀.signature} {vb o : ℕ}
    {S Tg : ℕ → SiteColour} (h : PaintOK T code act inProgram outP X ws passes y G ρ e vb o S Tg)
    (hG : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount e → ∀ C, G x C → G' x C) :
    PaintOK T code act inProgram outP X ws passes y G' ρ e vb o S Tg := by
  obtain ⟨F, hF, hg⟩ := h
  exact ⟨F, hF, fun x h1 h2 => hG x h1 h2 _ (hg x h1 h2)⟩

theorem paintOK_congr_vec_good {G : ℕ × ℕ → SiteColour → Prop} {ρ : H} {e : CExpr R₀.signature} {vb o : ℕ}
    {S S' Tg Tg' : ℕ → SiteColour}
    (hT : ∀ j < (runTgt ws e o).length, Tg j = Tg' j) (hS : ∀ j < inLen ws e, S j = S' j)
    (h : PaintOK T code act inProgram outP X ws passes y G ρ e vb o S Tg) :
    PaintOK T code act inProgram outP X ws passes y G ρ e vb o S' Tg' := by
  obtain ⟨F, ⟨ht, hs, hi⟩, hg⟩ := h
  refine ⟨F, ⟨fun j x hx => ?_, fun j x hx => ?_, hi⟩, hg⟩
  · obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.mp hx
    rw [ht j x hx, hT j (List.getElem?_eq_some_iff.mp hw).1]
  · obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.mp hx
    have := (List.getElem?_eq_some_iff.mp hw).1
    rw [length_runSrc] at this
    rw [hs j x hx, hS j this]

end Mono

theorem P_vcat {P : SiteColour → Prop} {n : ℕ} {V W : ℕ → SiteColour} (hV : ∀ j, P (V j)) (hW : ∀ j, P (W j))
    (j : ℕ) : P (vcat n V W j) := by
  unfold vcat; split
  · exact hV _
  · exact hW _

section Cross

variable {Q : PlusData} {Cat : PlusCatalogue Q} {ws₀ : WordProgram} {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {y : List (Fin d)} {P : SiteColour → Prop}

set_option hygiene false in
local notation "𝐏𝐏" => PaintOK T code act inProgram outP X ws (plusPasses ws) y (fun _ C => P C)

/-- **A tensor product with an occurrence-free second arm is coloured by its arms**, with colours of `P`. -/
theorem paintOK_tensor_free_pal (hactOne : ∀ t, act t 1 = 1) {ρ : H} {f g : CExpr Q.R.signature} {vb o : ℕ}
    {S Tf Tg' : ℕ → SiteColour} (hgo : OccFree g = true)
    (hf : 𝐏𝐏 (permLift (outP g) ρ) f vb o S Tf)
    (hg : 𝐏𝐏 ρ g (vb + nVars f) (o + leafCount f) (fun j => S (inLen ws f + j)) Tg') :
    𝐏𝐏 ρ (.tensor f g) vb o S (vcat (runTgt ws f o).length Tf Tg') :=
  paintOK_tensor hf hg (fun j hj => vcat_lt _ _ hj) (fun j => vcat_add _ _ _ _)
    (fun j _ => by rw [armMove_occFree_at hactOne hgo, SiteColour.push_one]) (fun _ => rfl)

variable (hbot : P SiteColour.bot)

include hbot in
/-- **An identity has equal colours at its two ends**, with colours of `P`. -/
theorem paintOK_identity_pal {ρ : H} {w : ℕ × Bool} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (hST : ∀ j < (portWordAt ws w).length, Tg j = S j) (hS : ∀ j, P (S j)) :
    𝐏𝐏 ρ (.identity w) vb o S Tg :=
  paintOK_identity hST (fun j _ => hS j) (fun _ => hbot)

include hbot in
/-- **A table of `D⁺` passing the letters after its first** takes the colours `U ++ [a]` to `[b] ++ U`, with colours
of `P`. -/
theorem paintOK_plusTable_pal {ρ : H} {l : ℕ} {s t : ℕ × Bool} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (hst : (portWordAt ws t).length ≤ (portWordAt ws s).length + 1)
    (hT : ∀ j, 0 < j → j < (portWordAt ws t).length → Tg j = S (j - 1)) (hS : ∀ j, P (S j)) (hTg : ∀ j, P (Tg j)) :
    𝐏𝐏 ρ (.table l s t) vb o S Tg :=
  paintOK_table (fun j hj hp => by
      obtain ⟨h0, hc⟩ := hp
      rw [hc]
      exact ⟨by omega, hT j h0 hj⟩) (fun j _ => hS j) (fun j _ => hTg j) (fun _ => hbot)

include hbot in
/-- **The inverse crossing of a colour letter with a port takes the colours `[a] ++ U` to `U ++ [b]`**, with colours
of `P`. -/
theorem paintOK_crossPinv_pal (hactOne : ∀ t, act t 1 = 1) (s c : Bool) (p : ℕ × Bool)
    (hcol : (portWordAt ws (Cat.colourPort ws₀ s c)).length = 1)
    (hd : (portWordAt ws (p.1, !p.2)).length = (portWordAt ws p).length)
    (hs : (portWordAt ws (Cat.catAddr ws₀ p.1 (!p.2) s c true, false)).length = (portWordAt ws p).length + 1)
    (ht : (portWordAt ws (Cat.catAddr ws₀ p.1 (!p.2) s c false, false)).length = (portWordAt ws p).length + 1)
    (ρ : H) (vb o : ℕ) (a b : SiteColour) (U : ℕ → SiteColour) (ha : P a) (hb : P b) (hU : ∀ j, P (U j)) :
    𝐏𝐏 ρ (Cat.crossPinv ws₀ s c p) vb o (vcat 1 (vone a) U) (vcat (portWordAt ws p).length U (vone b)) := by
  set m := (portWordAt ws p).length with hm
  let rU : ℕ → SiteColour := fun j => U (m - 1 - j)
  have hrU : ∀ j, P (rU j) := fun j => hU _
  let W₁ : ℕ → SiteColour := vcat (m + m) (vcat m U rU) (vcat 1 (vone a) U)
  let W₂ : ℕ → SiteColour := vcat m U (vcat (m + 1) (vcat 1 (vone b) rU) U)
  have hA : ∀ j, P (vcat 1 (vone a) U j) := P_vcat (fun _ => ha) hU
  have hW₁ : ∀ j, P (W₁ j) := P_vcat (P_vcat hU hrU) hA
  have hW₂ : ∀ j, P (W₂ j) := P_vcat hU (P_vcat (P_vcat (fun _ => hb) hrU) hU)
  unfold PlusCatalogue.crossPinv
  -- the first layer: the cup beside the colour and the port
  have h₁ : 𝐏𝐏 ρ (.tensor (.cup p) (.tensor (.identity (Cat.colourPort ws₀ s c)) (.identity p))) vb o
      (vcat 1 (vone a) U) W₁ := by
    have hc : 𝐏𝐏 (permLift (outP (.tensor (.identity (Cat.colourPort ws₀ s c)) (.identity p))) ρ) (.cup p) vb o
        (vcat 1 (vone a) U) (vcat m U rU) :=
      paintOK_cup (fun i hi => by
        have hi' : i < m := hi
        simp only [vcat, rU]
        split_ifs <;> first | omega | (congr 1; omega))
        (fun j _ => P_vcat hU hrU j) (fun _ => hbot)
    have hi : 𝐏𝐏 ρ (.tensor (.identity (Cat.colourPort ws₀ s c)) (.identity p))
        (vb + nVars (CExpr.cup (S := Q.R.signature) p)) (o + leafCount (CExpr.cup (S := Q.R.signature) p))
        (fun j => vcat 1 (vone a) U (inLen ws (CExpr.cup (S := Q.R.signature) p) + j)) (vcat 1 (vone a) U) := by
      have := paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (P := P) (ρ := ρ) (S := vcat 1 (vone a) U) (Tf := vone a) (Tg' := U) (g := .identity p) hactOne rfl
        (paintOK_identity_pal hbot (fun j hj => by rw [hcol] at hj; obtain rfl : j = 0 := (by omega); rfl) hA)
        (paintOK_identity_pal hbot (fun j _ => by simp [vcat, inLen, hcol]) (fun j => hA _))
        (vb := vb + nVars (CExpr.cup (S := Q.R.signature) p)) (o := o + leafCount (CExpr.cup (S := Q.R.signature) p))
      refine paintOK_congr_vec_good (fun j hj => ?_) (fun j _ => by simp [inLen]) this
      simp only [runTgt, lettersAt, List.length_map, List.length_range, hcol, vcat, vone]
    have := paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
      (ρ := ρ) hactOne (by rfl) hc hi
    refine paintOK_congr_vec_good (fun j hj => ?_) (fun j _ => rfl) this
    simp only [runTgt, lettersAt, List.length_append, List.length_map, List.length_range, List.length_reverse] at hj ⊢
    rfl
  -- the second layer: the table between two identities of the port
  have h₂ : 𝐏𝐏 ρ (.tensor (.identity p) (.tensor (Cat.crossProgram ws₀ s c (p.1, !p.2)) (.identity p)))
      (vb + nVars (CExpr.tensor (S := Q.R.signature) (.cup p) (.tensor (.identity (Cat.colourPort ws₀ s c))
        (.identity p))))
      (o + leafCount (CExpr.tensor (S := Q.R.signature) (.cup p) (.tensor (.identity (Cat.colourPort ws₀ s c))
        (.identity p)))) W₁ W₂ := by
    have hl : ∀ ρ' vb' o', 𝐏𝐏 ρ' (CExpr.identity (S := Q.R.signature) p) vb' o' W₁ U := fun _ _ _ =>
      paintOK_identity_pal hbot (fun j hj => by simp only [W₁, vcat]; vtac) hW₁
    have hx : ∀ ρ' vb' o', 𝐏𝐏 ρ' (Cat.crossProgram ws₀ s c (p.1, !p.2)) vb' o' (fun j => W₁ (m + j))
        (vcat 1 (vone b) rU) :=
      fun _ _ _ => paintOK_plusTable_pal hbot (by rw [hs, ht]; omega) (fun j h0 hj => by
        rw [ht] at hj
        simp only [W₁, vcat, vone, rU]; vtac) (fun j => hW₁ _) (P_vcat (fun _ => hb) hrU)
    have hr : ∀ ρ' vb' o', 𝐏𝐏 ρ' (CExpr.identity (S := Q.R.signature) p) vb' o'
        (fun j => W₁ (m + (inLen ws (Cat.crossProgram ws₀ s c (p.1, !p.2)) + j))) U :=
      fun _ _ _ => paintOK_identity_pal hbot (fun j hj => by
          simp only [inLen, PlusCatalogue.crossProgram, hs, W₁, vcat, vone]; vtac) (fun j => hW₁ _)
    have hin := fun (ρ' : H) (vb' o' : ℕ) => paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram)
      (outP := outP) (X := X) (y := y) (ρ := ρ') (vb := vb') (o := o') (g := .identity p) hactOne rfl (hx _ _ _)
      (hr _ _ _)
    refine paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl) (paintOK_tensor_free_pal (T := T) (code := code)
      (inProgram := inProgram) (outP := outP) (X := X) (y := y) (ρ := ρ) (f := .identity p) hactOne rfl (hl _ _ _)
      (paintOK_congr_vec_good (fun _ _ => rfl) (fun j _ => by simp only [inLen, ← hm]) (hin _ _ _)))
    simp only [runTgt, lettersAt, List.length_map, List.length_range, PlusCatalogue.crossProgram, ht] at hj ⊢
    simp only [W₂, vcat]
    split_ifs <;> first | rfl | omega
  -- the third layer: the cap beside the colour and the port
  have h₃ : 𝐏𝐏 ρ (.tensor (.identity p) (.tensor (.identity (Cat.colourPort ws₀ s c)) (.cap p)))
      (vb + nVars (CExpr.tensor (S := Q.R.signature) (.cup p) (.tensor (.identity (Cat.colourPort ws₀ s c))
        (.identity p))) + nVars (CExpr.tensor (S := Q.R.signature) (.identity p)
          (.tensor (Cat.crossProgram ws₀ s c (p.1, !p.2)) (.identity p))))
      (o + leafCount (CExpr.tensor (S := Q.R.signature) (.cup p) (.tensor (.identity (Cat.colourPort ws₀ s c))
        (.identity p))) + leafCount (CExpr.tensor (S := Q.R.signature) (.identity p)
          (.tensor (Cat.crossProgram ws₀ s c (p.1, !p.2)) (.identity p)))) W₂
      (vcat m U (vone b)) := by
    have hl : ∀ ρ' vb' o', 𝐏𝐏 ρ' (CExpr.identity (S := Q.R.signature) p) vb' o' W₂ U := fun _ _ _ =>
      paintOK_identity_pal hbot (fun j hj => by simp only [W₂, vcat]; vtac) hW₂
    have hcl : ∀ ρ' vb' o', 𝐏𝐏 ρ' (CExpr.identity (S := Q.R.signature) (Cat.colourPort ws₀ s c)) vb' o'
        (fun j => W₂ (m + j)) (vone b) := fun _ _ _ =>
      paintOK_identity_pal hbot (fun j hj => by
          rw [hcol] at hj
          obtain rfl : j = 0 := by omega
          simp only [W₂, vcat, vone]; vtac) (fun j => hW₂ _)
    have hcp : ∀ ρ' vb' o', 𝐏𝐏 ρ' (CExpr.cap (S := Q.R.signature) p) vb' o' (fun j => W₂ (m + (1 + j))) (vone b) :=
      fun _ _ _ => paintOK_cap (fun i hi => by
          have hi' : i < m := hi
          simp only [W₂, vcat, vone, rU]; vtac) (fun j _ => hW₂ _) (fun _ => hbot)
    have hin := fun (ρ' : H) (vb' o' : ℕ) => paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram)
      (outP := outP) (X := X) (y := y) (ρ := ρ') (vb := vb') (o := o') (g := .cap p) hactOne rfl (hcl _ _ _)
      (paintOK_congr_vec_good (fun _ _ => rfl) (fun j _ => by simp [inLen, hcol, Nat.add_comm]) (hcp _ _ _))
    refine paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl) (paintOK_tensor_free_pal (T := T) (code := code)
      (inProgram := inProgram) (outP := outP) (X := X) (y := y) (ρ := ρ) (f := .identity p) hactOne rfl (hl _ _ _)
      (paintOK_congr_vec_good (fun _ _ => rfl) (fun j _ => by simp only [inLen, ← hm]) (hin _ _ _)))
    simp only [runTgt, lettersAt, List.length_map, List.length_range, List.length_append, List.length_nil, hcol]
      at hj ⊢
    simp only [vcat, vone]
    split_ifs <;> first | rfl | omega
  exact paintOK_comp h₁ (paintOK_comp h₂ h₃)

include hbot in
/-- **An identity of ports keeps the colours**, with colours of `P`. -/
theorem paintOK_idPorts_pal (hactOne : ∀ t, act t 1 = 1) :
    ∀ (Ys : List (ℕ × Bool)) (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour), (∀ j, Tg j = S j) → (∀ j, P (S j)) →
      𝐏𝐏 ρ (Cat.idPorts ws₀ Ys) vb o S Tg
  | [], ρ, vb, o, S, Tg, h, hP => paintOK_identity_pal hbot (fun j _ => h j) hP
  | [p], ρ, vb, o, S, Tg, h, hP => paintOK_identity_pal hbot (fun j _ => h j) hP
  | p :: q :: ps, ρ, vb, o, S, Tg, h, hP => by
      simp only [PlusCatalogue.idPorts]
      refine paintOK_tensor (Sf := S) (Tf := Tg)
        (Sg := fun j => S (inLen ws (CExpr.identity (S := Q.R.signature) p) + j))
        (Tg' := fun j => Tg ((runTgt ws (CExpr.identity (S := Q.R.signature) p) o).length + j))
        (paintOK_identity_pal hbot (fun j _ => h j) hP)
        (paintOK_idPorts_pal hactOne (q :: ps) ρ _ _ _ _ (fun j => ?_) (fun j => hP _))
        (fun _ _ => rfl) (fun _ => rfl) (fun j _ => ?_) (fun _ => rfl)
      · rw [h]
        congr 1
        simp [runTgt, lettersAt, inLen]
      · rw [armMove_occFree_at hactOne (occFree_idPorts Cat ws₀ _), SiteColour.push_one]

include hbot in
/-- **The crossing of the colour wire with one port from its left takes `[a] ++ U` to `U ++ [b]`**, with colours of
`P`. -/
theorem paintOK_crossRightY_pal (hactOne : ∀ t, act t 1 = 1) (s : Bool) (Y : ℕ × Bool)
    (hcol : (portWordAt ws (Cat.colourPort ws₀ s false)).length = 1)
    (hd : (portWordAt ws (Y.1, !Y.2)).length = (portWordAt ws Y).length)
    (hs : (portWordAt ws (Cat.catAddr ws₀ Y.1 (!Y.2) s false true, false)).length = (portWordAt ws Y).length + 1)
    (ht : (portWordAt ws (Cat.catAddr ws₀ Y.1 (!Y.2) s false false, false)).length = (portWordAt ws Y).length + 1)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0)
    (ρ : H) (vb o : ℕ) (a b : SiteColour) (U : ℕ → SiteColour) (ha : P a) (hb : P b) (hU : ∀ j, P (U j)) :
    𝐏𝐏 ρ (Cat.crossRight ws₀ s false [Y]) vb o (vcat 1 (vone a) U) (vcat (portWordAt ws Y).length U (vone b)) := by
  set m := (portWordAt ws Y).length with hm
  have hB : ∀ j, P (vcat m U (vone b) j) := P_vcat hU (fun _ => hb)
  simp only [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts]
  refine paintOK_comp (W := vcat m U (vone b)) ?_ ?_
  · refine paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := .identity (Cat.emptyAddr ws₀, false)) hactOne rfl
        (paintOK_crossPinv_pal hbot hactOne s false Y hcol hd hs ht _ vb o a b U ha hb hU)
        (paintOK_identity_pal hbot (Tg := vone b) (fun j hj => by rw [hemp] at hj; omega)
          (fun j => P_vcat (fun _ => ha) hU _)))
    simp only [runTgt, PlusCatalogue.crossPinv, lettersAt, List.length_append, List.length_map, List.length_range,
      List.length_nil, hcol, hemp] at hj ⊢
    simp only [vcat, vone]
    vtac
  · refine paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl)
      (paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
        (g := .identity (Cat.colourPort ws₀ s false)) hactOne rfl
        (paintOK_identity_pal hbot (Tg := U) (fun j hj => by simp only [vcat]; vtac) hB)
        (paintOK_identity_pal hbot (Tg := vone b) (fun j hj => by
            rw [hcol] at hj
            simp only [vcat, vone, inLen, ← hm]; vtac) (fun j => hB _)))
    simp only [runTgt, lettersAt, List.length_append, List.length_map, List.length_range, hcol] at hj ⊢
    simp only [vcat, vone, ← hm]
    vtac

include hbot in
/-- **The crossing of a colour letter from the right with a string of ports takes `U ++ [a]` to `[a] ++ U`**, with
colours of `P`. -/
theorem paintOK_crossLeftRev_pal (hactOne : ∀ t, act t 1 = 1) (s c : Bool)
    (hcol : (portWordAt ws (Cat.colourPort ws₀ s c)).length = 1)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0) :
    ∀ L : List (ℕ × Bool), CrossLeftOK (Cat := Cat) (ws₀ := ws₀) (ws := ws) s c L →
      ∀ (ρ : H) (vb o : ℕ) (U : ℕ → SiteColour) (a : SiteColour), P a → (∀ j, P (U j)) →
        𝐏𝐏 ρ (Cat.crossLeftRev ws₀ s c L) vb o (vcat (portsLenW ws L) U (vone a)) (vcat 1 (vone a) U)
  | [], _, ρ, vb, o, U, a, ha, hU => paintOK_identity_pal hbot (fun j hj => by
      rw [hcol] at hj
      obtain rfl : j = 0 := by omega
      simp [vcat, vone, portsLenW]) (P_vcat hU (fun _ => ha))
  | q :: rest, h, ρ, vb, o, U, a, ha, hU => by
      have hrest : CrossLeftOK (Cat := Cat) (ws₀ := ws₀) (ws := ws) s c rest :=
        fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      have hq := h q List.mem_cons_self
      have hlens := crossLeftRev_lens s c hcol hemp rest hrest
      set nr := portsLenW ws rest with hnr
      set nq := (portWordAt ws q).length with hnq
      have hn : portsLenW ws (q :: rest) = nq + nr := by simp [portsLenW, hnr, hnq]
      rw [hn]
      let S : ℕ → SiteColour := vcat (nq + nr) U (vone a)
      let W : ℕ → SiteColour := vcat nr S (vcat 1 (vone a) (fun j => U (nr + j)))
      have hS : ∀ j, P (S j) := P_vcat hU (fun _ => ha)
      have hW : ∀ j, P (W j) := P_vcat hS (P_vcat (fun _ => ha) (fun _ => hU _))
      have ha' := paintOK_crossLeftRev_pal hactOne s c hcol hemp rest hrest
        (permLift (outP (.identity q)) ρ)
        (vb + nVars (CExpr.tensor (S := Q.R.signature) (Cat.idPorts ws₀ rest.reverse) (Cat.crossLeft1 ws₀ s c q)))
        (o + leafCount (CExpr.tensor (S := Q.R.signature) (Cat.idPorts ws₀ rest.reverse) (Cat.crossLeft1 ws₀ s c q)))
        U a ha hU
      simp only [PlusCatalogue.crossLeftRev]
      refine paintOK_comp (W := W) ?_ ?_
      · -- the identities beside the crossing of the last port
        have hi : inLen ws (Cat.idPorts ws₀ rest.reverse) = nr := by
          rw [inLen_idPorts_gen hemp, portsLenW_reverse]
        refine paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl)
          (paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
            (g := Cat.crossLeft1 ws₀ s c q) hactOne rfl
            (paintOK_idPorts_pal hbot hactOne rest.reverse _ vb o S S (fun _ => rfl) hS)
            (paintOK_plusTable_pal hbot (Tg := vcat 1 (vone a) (fun j => U (nr + j)))
              (by rw [hq.1, hq.2]; omega)
              (fun j h0 hj => by
                rw [hq.2] at hj
                rw [hi]
                simp only [S, vcat, vone]
                vtac) (fun j => hS _) (P_vcat (fun _ => ha) (fun _ => hU _))))
        rw [length_runTgt_idPorts_gen hemp, portsLenW_reverse]
      · -- the crossing of the rest beside the identity of the last port
        refine paintOK_congr_vec_good (fun j hj => ?_) (fun _ _ => rfl)
          (paintOK_tensor_free_pal (T := T) (code := code) (inProgram := inProgram) (outP := outP) (X := X) (y := y)
            (g := .identity q) hactOne rfl
            (paintOK_congr_vec_good (fun _ _ => rfl) (fun j hj => by
                rw [hlens.1] at hj
                simp only [W, S, vcat, vone]
                vtac) ha')
            (paintOK_identity_pal hbot (Tg := fun j => U (nr + j)) (fun j hj => by
                rw [hlens.1]
                simp only [W, S, vcat, vone]
                vtac) (fun j => hW _)))
        rw [hlens.2]
        simp only [runTgt, PlusCatalogue.crossLeftRev, lettersAt, List.length_append] at hj
        simp only [vcat, vone]
        vtac

end Cross

end SymPlGH.Paper.Section14Record
