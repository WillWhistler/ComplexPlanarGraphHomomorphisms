module

public import SymPlGH.Paper.Section14RecordMoveWLPTrees
public import SymPlGH.Even.Direct.JunctionNatural
public import SymPlGH.Even.Direct.RecipeRanges
public import SymPlGH.Even.Direct.Compile.CompileRotate
public import SymPlGH.Decision.Even.Open.Names

/-!
# The content of the face beyond the leg of `P_z` (Lemma 14.11)

The content written for the face beyond the leg of `P_z` (`beyondNodes`) is its old content `ρ`, on the reading
`P U S`, rotated to start at the string `U`, juxtaposed after the emitted vector `E` on `Y N^∨ W`, closed along `W`
against `U`, and rotated back. Its value on `P Y N^∨ S` is the sum over the indices `w` of `W` of `E(Y N^∨ w)`
times `ρ(P w^rev S)` (`beyond_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open (sumVars assign map_assign sumVars_eq_sumOver assign_of_not_mem)
open scoped BigOperators

/-- **The value of the content of the face beyond the leg of `P_z`.** -/
theorem beyond_value (dim : ℕ → ℕ) (E V : NVal) (a b u p s : ℕ) (hE : E.tgt.length = a + b + u)
    (hV : V.tgt.length = p + u + s) (xp y nn xs : List ℕ) (hp : xp.length = p) (hy : y.length = a)
    (hn : nn.length = b) (hs : xs.length = s) :
    (NVal.rotateOut (a + b + s) (NVal.closeOut dim (a + b) u (NVal.tensor E (NVal.rotateOut p V)))).f
        (xp ++ y ++ nn ++ xs) [] =
      sumOver dim (E.tgt.drop (a + b)) fun w => E.f (y ++ nn ++ w) [] * V.f (xp ++ w.reverse ++ xs) [] := by
  set V1 := NVal.rotateOut p V with hV1
  set V2 := NVal.tensor E V1 with hV2
  set V3 := NVal.closeOut dim (a + b) u V2 with hV3
  have l1 : V1.tgt.length = p + u + s := by
    simp only [hV1, NVal.rotateOut, List.length_append, List.length_drop, List.length_take, hV]; omega
  have l2 : V2.tgt.length = a + b + u + (p + u + s) := by
    simp only [hV2, NVal.tensor, List.length_append, l1, hE]
  have l3 : V3.tgt.length = a + b + p + s := by
    simp only [hV3, NVal.closeOut, List.length_append, List.length_take, List.length_drop, l2]; omega
  have h4 : (NVal.rotateOut (a + b + s) V3).f (xp ++ y ++ nn ++ xs) [] = V3.f (y ++ nn ++ xs ++ xp) [] := by
    show V3.f ((xp ++ y ++ nn ++ xs).drop (V3.tgt.length - (a + b + s)) ++
      (xp ++ y ++ nn ++ xs).take (V3.tgt.length - (a + b + s))) [] = _
    rw [l3, show a + b + p + s - (a + b + s) = p by omega, List.append_assoc, List.append_assoc,
      List.drop_left' hp, List.take_left' hp]
    simp
  rw [h4]
  show sumOver dim ((V2.tgt.drop (a + b)).take u) (fun w => V2.f ((y ++ nn ++ xs ++ xp).take (a + b) ++ w ++
    w.reverse ++ (y ++ nn ++ xs ++ xp).drop (a + b)) []) = _
  have hW : (V2.tgt.drop (a + b)).take u = E.tgt.drop (a + b) := by
    show ((E.tgt ++ V1.tgt).drop (a + b)).take u = _
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega),
      List.take_of_length_le (by simp; omega)]
  rw [hW]
  refine sumOver_congr dim _ fun w hw => ?_
  have hwl : w.length = u := by rw [hw.length_eq.symm]; simp; omega
  have e₁ : (y ++ nn ++ xs ++ xp).take (a + b) = y ++ nn := by
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc y, List.take_left' (by simp; omega)]
  have e₂ : (y ++ nn ++ xs ++ xp).drop (a + b) = xs ++ xp := by
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc y, List.drop_left' (by simp; omega)]
  rw [e₁, e₂]
  show E.f ((y ++ nn ++ w ++ w.reverse ++ (xs ++ xp)).take E.tgt.length) ([].take E.src.length) *
    V1.f ((y ++ nn ++ w ++ w.reverse ++ (xs ++ xp)).drop E.tgt.length) ([].drop E.src.length) = _
  rw [hE, List.take_nil, List.drop_nil, List.append_assoc (y ++ nn ++ w), List.take_left' (by simp; omega),
    List.drop_left' (by simp; omega)]
  congr 1
  show V.f ((w.reverse ++ (xs ++ xp)).drop (V.tgt.length - p) ++ (w.reverse ++ (xs ++ xp)).take (V.tgt.length - p))
    [] = _
  rw [hV, show p + u + s - p = u + s by omega, ← List.append_assoc, List.drop_left' (by simp; omega),
    List.take_left' (by simp; omega)]
  simp [List.append_assoc]

theorem sumOver_sum (dim : ℕ → ℕ) {ι : Type} (s : Finset ι) :
    ∀ (W : Word) (g : ι → List ℕ → ℂ), sumOver dim W (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, sumOver dim W (g i)
  | [], _ => rfl
  | a :: W, g => by
    simp only [sumOver]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => sumOver_sum dim s W _

/-- **The sum over the indices of a word read backwards.** -/
theorem sumOver_reverse (dim : ℕ → ℕ) : ∀ (W : Word) (F : List ℕ → ℂ),
    sumOver dim W F = sumOver dim W.reverse (fun v => F v.reverse)
  | [], _ => rfl
  | a :: W, F => by
    rw [List.reverse_cons, sumOver_append_words]
    simp only [sumOver]
    rw [← sumOver_sum]
    rw [sumOver_reverse dim W (fun l => ∑ i : Fin (dim a.1), F (i.val :: l))]
    refine sumOver_congr dim _ fun v _ => ?_
    simp [List.reverse_append]

theorem valid_map_iff (dim : ℕ → ℕ) (ltr : ℕ → Letter) (f : ℕ → ℕ) :
    ∀ Z : List ℕ, Valid dim (Z.map ltr) (Z.map f) ↔ ∀ x ∈ Z, f x < dim (ltr x).1
  | [] => by simp [Valid]
  | x :: Z => by
    simp only [Valid, List.map_cons, List.forall₂_cons, List.mem_cons, forall_eq_or_imp]
    rw [← Valid, valid_map_iff dim ltr f Z]

theorem sumOver_valid_congr (dim : ℕ → ℕ) : ∀ {W W' : Word}, W.map Prod.fst = W'.map Prod.fst →
    ∀ {x : List ℕ}, Valid dim W x → Valid dim W' x
  | [], [], _, _, h => h
  | (n, _) :: W, (n', _) :: W', e, x, h => by
    simp only [List.map_cons, List.cons.injEq] at e
    cases h with
    | cons h₁ h₂ => exact List.Forall₂.cons (e.1 ▸ h₁) (sumOver_valid_congr dim e.2 h₂)

/-- **The content of the face beyond the leg of `P_z` agrees with the composite of the state**: for the old content
`ρ` on the legs `Pre ++ ss ++ Suf`, the map `R` of the state matching it after the rotation `t`, the emitted vector
`E` with `E(a ++ b ++ w) = c L(w ++ a, b)` on the letters `Wt` (as long as `ss`, backwards), and the composite of the
state on the new legs `Pre ++ y ++ nn ++ Suf` (rotated by `t'`), the composite at the rotated indices is the sum over
the indices `w` of `E(y nn w) ρ(p w^rev s)`. -/
theorem beyond_content (dim : ℕ → ℕ) (ltr : ℕ → Letter) (Pre ss Suf y nn : List ℕ)
    (hnd : (Pre ++ ss ++ Suf ++ y ++ nn).Nodup) (Wt : Word)
    (hWt : Wt.map Prod.fst = ((ss.map ltr).map Prod.fst).reverse)
    (R ρ : List ℕ → ℂ) (t : ℕ)
    (hR : ∀ l, Valid dim ((Pre ++ ss ++ Suf).map ltr) l → R (l.rotate t) = ρ l)
    (E : List ℕ → ℂ) (c : ℂ) (L : List ℕ → List ℕ → ℂ)
    (hE : ∀ a b w, a.length = y.length → b.length = nn.length → w.length = ss.length → Valid dim (y.map ltr) a →
      Valid dim (nn.map ltr) b → Valid dim Wt w → E (a ++ b ++ w) = c * L (w ++ a) b)
    (R' : List ℕ → ℂ) (t' : ℕ)
    (hR' : ∀ ℓ : ℕ → ℕ, R' (((Pre ++ y ++ nn ++ Suf).rotate t').map ℓ) =
      sumVars (fun m => dim (ltr m).1) ss (fun ℓ₁ => c * L ((ss.map ℓ₁).reverse ++ y.map ℓ₁) (nn.map ℓ₁) *
        R (((Pre ++ ss ++ Suf).rotate t).map ℓ₁)) ℓ)
    (l : List ℕ) (hl : Valid dim ((Pre ++ y ++ nn ++ Suf).map ltr) l) :
    R' (l.rotate t') = sumOver dim Wt (fun w =>
      E ((l.drop Pre.length).take y.length ++ (l.drop (Pre.length + y.length)).take nn.length ++ w) *
        ρ (l.take Pre.length ++ w.reverse ++ l.drop (Pre.length + y.length + nn.length))) := by
  have hvl : ∀ {W : Word} {x : List ℕ}, Valid dim W x → x.length = W.length := fun h => h.length_eq.symm
  have hnd' := hnd
  simp only [List.nodup_append, List.mem_append] at hnd'
  obtain ⟨⟨⟨⟨hPre, hss, hPs⟩, hSuf, hPsS⟩, hy, hPsSy⟩, hnn, hPsSyn⟩ := hnd'
  have hNL : (Pre ++ y ++ nn ++ Suf).Nodup := by
    simp only [List.nodup_append, List.mem_append]
    refine ⟨⟨⟨hPre, hy, fun a ha b hb => hPsSy a (.inl (.inl ha)) b hb⟩, hnn, fun a ha b hb => ?_⟩, hSuf,
      fun a ha b hb => ?_⟩
    · rcases ha with ha | ha
      · exact hPsSyn a (.inl (.inl (.inl ha))) b hb
      · exact hPsSyn a (.inr ha) b hb
    · rcases ha with (ha | ha) | ha
      · exact hPsS a (.inl ha) b hb
      · exact fun e => hPsSy b (.inr hb) a ha e.symm
      · exact fun e => hPsSyn b (.inl (.inr hb)) a ha e.symm
  have hdisj : ∀ x ∈ Pre ++ y ++ nn ++ Suf, x ∉ ss := by
    intro x hx hxs
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hPs x hx x hxs rfl
    · exact hPsSy x (.inl (.inr hxs)) x hx rfl
    · exact hPsSyn x (.inl (.inl (.inr hxs))) x hx rfl
    · exact hPsS x (.inr hxs) x hx rfl
  have hssnd : ss.Nodup := hss
  set NL := Pre ++ y ++ nn ++ Suf with hNLdef
  have hlen : l.length = NL.length := by rw [hvl hl]; simp
  set ℓ := assign (fun _ => 0) NL l
  have hmap : NL.map ℓ = l := map_assign _ NL l hNL hlen
  have hrot : l.rotate t' = (NL.rotate t').map ℓ := by rw [List.map_rotate, hmap]
  have hlv : ∀ x ∈ NL, ℓ x < dim (ltr x).1 := by
    rw [← hmap] at hl; exact (valid_map_iff dim ltr ℓ NL).1 hl
  rw [hrot, hR' ℓ, sumVars_eq_sumOver dim ltr]
  have hP : l.take Pre.length = Pre.map ℓ := by
    rw [← hmap]; simp only [hNLdef, List.map_append, List.append_assoc]; exact List.take_left' (by simp)
  have hY : (l.drop Pre.length).take y.length = y.map ℓ := by
    rw [← hmap]; simp only [hNLdef, List.map_append, List.append_assoc]
    rw [List.drop_left' (by simp)]; exact List.take_left' (by simp)
  have hN : (l.drop (Pre.length + y.length)).take nn.length = nn.map ℓ := by
    rw [← hmap]; simp only [hNLdef, List.map_append, List.append_assoc]
    rw [show Pre.length + y.length = (Pre.map ℓ ++ y.map ℓ).length by simp, ← List.append_assoc,
      List.drop_left, List.take_left' (by simp)]
  have hS : l.drop (Pre.length + y.length + nn.length) = Suf.map ℓ := by
    rw [← hmap]; simp only [hNLdef, List.map_append]
    rw [show Pre.length + y.length + nn.length = (Pre.map ℓ ++ y.map ℓ ++ nn.map ℓ).length by
      simp [Nat.add_assoc], List.drop_left]
  rw [hP, hY, hN, hS, sumOver_reverse, sumOver_congr_fst dim (W' := Wt) (by rw [List.map_reverse, hWt])]
  refine sumOver_congr dim _ fun w hw => ?_
  have hwl : w.length = ss.length := by
    rw [hvl hw, ← List.length_map (f := Prod.fst), hWt]; simp
  set ℓ₁ := assign ℓ ss w.reverse
  have hvss : ss.map ℓ₁ = w.reverse := map_assign ℓ ss w.reverse hssnd (by simp [hwl])
  have off : ∀ z : List ℕ, (∀ x ∈ z, x ∈ NL) → z.map ℓ₁ = z.map ℓ := fun z hz =>
    List.map_congr_left fun x hx => assign_of_not_mem ℓ ss w.reverse (hdisj x (hz x hx))
  have eP := off Pre (fun x hx => by simp [hNLdef, hx])
  have eY := off y (fun x hx => by simp [hNLdef, hx])
  have eN := off nn (fun x hx => by simp [hNLdef, hx])
  have eS := off Suf (fun x hx => by simp [hNLdef, hx])
  have hv : Valid dim ((Pre ++ ss ++ Suf).map ltr) ((Pre ++ ss ++ Suf).map ℓ₁) := by
    rw [valid_map_iff]
    intro x hx
    by_cases hxs : x ∈ ss
    · -- the index of a summed name comes from `w`
      have hw' : Valid dim (ss.map ltr) (ss.map ℓ₁) := by
        rw [hvss]
        have hw₂ : Valid dim Wt.reverse w.reverse := by
          unfold Valid at hw ⊢
          exact List.forall₂_reverse_iff.mpr hw
        have : Valid dim (ss.map ltr) w.reverse :=
          (sumOver_valid_congr dim (by rw [List.map_reverse, hWt]; simp) hw₂)
        exact this
      exact (valid_map_iff dim ltr ℓ₁ ss).1 hw' x hxs
    · show assign ℓ ss w.reverse x < _
      rw [assign_of_not_mem ℓ ss w.reverse hxs]
      refine hlv x ?_
      simp only [List.mem_append] at hx
      simp only [hNLdef, List.mem_append]
      tauto
  have vb : Valid dim (nn.map ltr) (nn.map ℓ) := by
    apply (valid_map_iff dim ltr ℓ nn).2
    intro x hx
    apply hlv
    simp [hNLdef, hx]
  have va : Valid dim (y.map ltr) (y.map ℓ) := by
    apply (valid_map_iff dim ltr ℓ y).2
    intro x hx
    apply hlv
    simp [hNLdef, hx]
  rw [hvss, List.reverse_reverse, eY, eN, List.map_rotate, hR _ hv, hE _ _ _ (by simp) (by simp) hwl va vb hw]
  simp only [List.map_append, eP, eS, hvss]

end SymPlGH.Paper.Section14Record
