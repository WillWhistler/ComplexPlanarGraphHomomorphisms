module

public import SymPlGH.Even.Direct.White.WhitePetalUnglueEval

/-!
# The ungluing writer

Section 14 (the folded body `J(ω_B ⊗ cup_N)`), Section 14 (the current cup is
a bounded coupon). An owner `J ∘ (f_B ⊗ ω)` whose last factor is a coupon state `ω` on the word at `y` is replaced by
the owner with that factor unglued (`unglueLast`), its new last port, reached through the current cup `κ`, reading a
born wire `r` flagged, and by the coupon `ω` reading `r`; the dual of the word at `y`, the word of the current cup
(the dual followed by the word) and the letter of the word at `y` as a letter node in its own orientation are written
after the program, and `r` reads that letter node (`unglueWriteLast`): the born wire starts its strand read forward
(Section 14). When `κ` reads the genuine cup and the word at `y` has one letter, the value is kept,
`r` carries the word at `y`, the drawing stays well formed, and an owner in the owner form stays in it
(`unglueWriteLast_spec`, `ownerForm_unglueLast`). The first factor is unglued the same way, the new port first
(`unglueWriteFirst`, `unglueWriteFirst_spec`, `ownerForm_unglueFirst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **The letter node of a born wire** (Section 14: the wire born by an ungluing carries the current letter
of its vacuum and starts a new strand, read forward from its start, Lemma 14.34): the first letter of a word, as a
letter
node in its own orientation (Section 14: a fixed letter carries its orientation). -/
def unglueLetter (w : Word) : WordNode ℕ ℕ := .letter (w.headD (0, false)).1 (w.headD (0, false)).2

/-- **The words written by an ungluing**: the dual of the word at `y`, then that dual followed by the word at `y`, the
word of the current cup, then the letter of the word at `y` as a letter node, the word of the born wire. -/
def unglueWords (m : Macro) (y : ℕ) : WordProgram := [.dual y, .cat m.1.length y, unglueLetter (m.1.word y)]

/-- **The ungluing writer, last factor** (Section 14): the owner `v` replaced by the owner with its last factor unglued,
reading the born wire `r` flagged as a new last port through the current cup `κ` (from the empty word at `x`), and the
coupon `ω` reading `r`; the words of the ungluing written after the program; `r` reads the letter node of the word at
`y`. -/
def unglueWriteLast (m : Macro) (v : MacroVertex) (vb J : Expr) (κ ω x y r : ℕ) : Macro :=
  (m.extendWords (unglueWords m y)).replaceRegion [v]
    [(.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length),v.2 ++ [(r,true)]),(.inl ω,[(r,false)])] []
    [(r,m.1.length + 2)]

/-- **The ungluing writer, first factor** (Section 14): as `unglueWriteLast`, the born wire `r` read
as a new first port.
-/
def unglueWriteFirst (m : Macro) (v : MacroVertex) (va J : Expr) (κ ω x y r : ℕ) : Macro :=
  (m.extendWords (unglueWords m y)).replaceRegion [v]
    [(.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length),(r,true) :: v.2),(.inl ω,[(r,false)])] []
    [(r,m.1.length + 2)]

/-- The dual node written after the program reads the dual word. -/
theorem word_dual_snoc (ws : WordProgram) {y : ℕ} :
    (ws ++ [WordNode.dual y]).word ws.length = WordNode.dualWord (ws.word y) := by
  rw [WordProgram.word_snoc']
  rfl

/-- **The words of an ungluing**: the program grows by three nodes, the old words stay, the first new node reads the
dual of the word at `y`, the second the dual followed by the word, and the third the first letter of the word. -/
theorem unglueWords_spec (m : Macro) {y : ℕ} (iy : y < m.1.length) :
    (m.1 ++ unglueWords m y).length = m.1.length + 3 ∧
      (∀ i < m.1.length, (m.1 ++ unglueWords m y).word i = m.1.word i) ∧
      (m.1 ++ unglueWords m y).word m.1.length = WordNode.dualWord (m.1.word y) ∧
      (m.1 ++ unglueWords m y).word (m.1.length + 1) = WordNode.dualWord (m.1.word y) ++ m.1.word y ∧
      (m.1 ++ unglueWords m y).word (m.1.length + 2) = [(m.1.word y).headD (0, false)] := by
  have e : m.1 ++ unglueWords m y =
      ((m.1 ++ [WordNode.dual y]) ++ [WordNode.cat m.1.length y]) ++ [unglueLetter (m.1.word y)] := by
    simp [unglueWords]
  have l₁ : (m.1 ++ [WordNode.dual y]).length = m.1.length + 1 := by simp
  have l₂ : ((m.1 ++ [WordNode.dual y]) ++ [WordNode.cat m.1.length y]).length = m.1.length + 2 := by simp
  have w₂ : ∀ i < m.1.length + 2, (m.1 ++ unglueWords m y).word i =
      ((m.1 ++ [WordNode.dual y]) ++ [WordNode.cat m.1.length y]).word i := by
    intro i hi
    rw [e]
    exact WordProgram.word_append _ _ (by rw [l₂]; exact hi)
  have w₁ : ∀ i < m.1.length + 1, ((m.1 ++ [WordNode.dual y]) ++ [WordNode.cat m.1.length y]).word i =
      (m.1 ++ [WordNode.dual y]).word i := fun i hi => WordProgram.word_append _ _ (by rw [l₁]; exact hi)
  refine ⟨by simp [unglueWords], fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [w₂ i (by omega), w₁ i (by omega)]
    exact WordProgram.word_append _ _ hi
  · rw [w₂ _ (by omega), w₁ _ (by omega)]
    exact word_dual_snoc m.1
  · rw [w₂ _ (by omega), show m.1.length + 1 = (m.1 ++ [WordNode.dual y]).length from l₁.symm,
      WordProgram.word_snoc']
    show (m.1 ++ [WordNode.dual y]).word m.1.length ++ (m.1 ++ [WordNode.dual y]).word y = _
    rw [word_dual_snoc, WordProgram.word_append _ _ iy]
  · rw [e, show m.1.length + 2 = ((m.1 ++ [WordNode.dual y]) ++ [WordNode.cat m.1.length y]).length from l₂.symm,
      WordProgram.word_snoc']
    rfl

/-- **The word of the born wire is the word at `y`** when that word has one letter. -/
theorem word_unglueLetter (m : Macro) {y : ℕ} (iy : y < m.1.length) (hone : (m.1.word y).length = 1) :
    (m.1 ++ unglueWords m y).word (m.1.length + 2) = m.1.word y := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hone
  rw [(unglueWords_spec m iy).2.2.2.2, ha]
  rfl

/-- **The current cup of an ungluing reads the genuine cup** when its entries on the dual of the word at `y` followed
by that word are `1` exactly on reversed halves. -/
theorem cupCoupon_unglue {K : Type} [CommRing K] (A : Alphabet K) (m : Macro) {κ x y : ℕ} (iy : y < m.1.length)
    (ix : x < m.1.length) (hx : m.1.word x = [])
    (hκ : ∀ u t, Valid A.dim (WordNode.dualWord (m.1.word y)) u → Valid A.dim (m.1.word y) t →
      A.coupon κ [] (WordNode.dualWord (m.1.word y) ++ m.1.word y) (u ++ t) [] = if t = u.reverse then 1 else 0) :
    CupCoupon A (m.1 ++ unglueWords m y) κ x (m.1.length + 1) m.1.length := by
  obtain ⟨-, old, wz, ww, -⟩ := unglueWords_spec m iy
  refine ⟨by rw [old x ix, hx], by rw [ww, wz, dualWord_dualWord], fun u t vu vt => ?_⟩
  rw [ww]
  rw [wz] at vu
  rw [wz, dualWord_dualWord] at vt
  exact hκ u t vu vt

section Spec

variable {K : Type} [CommRing K] (A : Alphabet K)

/-- The colours of the ports of a node avoiding a ribbon, read at an assignment updated on that ribbon. -/
theorem flatMap_portColour_update' {ports : List (ℕ × Bool)} {e : ℕ} (avoid : ∀ q ∈ ports, q.1 ≠ e)
    (c : ℕ → List ℕ) (l : List ℕ) :
    ports.flatMap (portColour (Function.update c e l)) = ports.flatMap (portColour c) :=
  List.flatMap_congr fun q hq => by simp only [portColour,Function.update_of_ne (avoid q hq)]

/-- **The ungluing of the last factor keeps the value, well-formedness, the other nodes and the
words** (for Lemma 14.13). -/
theorem unglueWriteLast_spec (m : Macro) (wf : m.WellFormed) {v : MacroVertex} {Z : List MacroVertex}
    (hn : m.2.2.Perm (v :: Z)) {vb J : Expr} {κ ω x y r : ℕ}
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J))
    (hx : m.1.word x = []) (hb : vb.src m.1 = []) (hsrc : J.src m.1 = vb.tgt m.1 ++ m.1.word y)
    (htgt : J.tgt m.1 = v.2.flatMap (portWord (macroWord m))) (fresh : r ∉ m.2.1.map Prod.fst)
    (hκ : ∀ u t, Valid A.dim (WordNode.dualWord (m.1.word y)) u → Valid A.dim (m.1.word y) t →
      A.coupon κ [] (WordNode.dualWord (m.1.word y) ++ m.1.word y) (u ++ t) [] = if t = u.reverse then 1 else 0)
    (hone : (m.1.word y).length = 1) :
    macroDenote A m = macroDenote A (unglueWriteLast m v vb J κ ω x y r) ∧
      (unglueWriteLast m v vb J κ ω x y r).WellFormed ∧
      (unglueWriteLast m v vb J κ ω x y r).2.2.Perm
        (Z ++ [(.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length),v.2 ++ [(r,true)]),(.inl ω,[(r,false)])]) ∧
      (unglueWriteLast m v vb J κ ω x y r).1 = m.1 ++ unglueWords m y ∧
      macroWord (unglueWriteLast m v vb J κ ω x y r) r = m.1.word y ∧
      (∀ e, e ∈ (unglueWriteLast m v vb J κ ω x y r).2.1.map Prod.fst ↔ e ∈ m.2.1.map Prod.fst ∨ e = r) ∧
      ∀ e ∈ m.2.1.map Prod.fst, macroWord (unglueWriteLast m v vb J κ ω x y r) e = macroWord m e := by
  have wf₁ : (m.extendWords (unglueWords m y)).WellFormed := m.wellFormed_extendWords wf _
  have vIn : v ∈ m.2.2 := hn.symm.subset List.mem_cons_self
  have inside := wf.recipes v vIn _ hv
  obtain ⟨⟨ib,⟨ix,iy⟩⟩,iJ⟩ := inside
  have sub : [v].Subperm m.2.2 := (List.sublist_append_left [v] Z).subperm.trans hn.symm.subperm
  have portName : ∀ q ∈ v.2, q.1 ∈ m.2.1.map Prod.fst := fun q hq => wf.ports v vIn q hq
  have avoid : ∀ q ∈ v.2, q.1 ≠ r := fun q hq e => fresh (e ▸ portName q hq)
  obtain ⟨len₁, oldW, wz₀, -, -⟩ := unglueWords_spec m iy
  have wy : (m.1 ++ unglueWords m y).word y = m.1.word y := oldW y iy
  have wx : (m.1 ++ unglueWords m y).word x = m.1.word x := oldW x ix
  have wz : (m.1 ++ unglueWords m y).word m.1.length = WordNode.dualWord ((m.1 ++ unglueWords m y).word y) := by
    rw [wy]; exact wz₀
  have hcup := cupCoupon_unglue A m iy ix hx hκ
  have wb := Expr.words_append m.1 (unglueWords m y) vb ib
  have wJ := Expr.words_append m.1 (unglueWords m y) J iJ
  have wordSame : ∀ e ∈ m.2.1.map Prod.fst, macroWord (m.extendWords (unglueWords m y)) e = macroWord m e :=
    fun e he => macroWord_extendWords m wf _ e he
  have rWord : macroWord (unglueWriteLast m v vb J κ ω x y r) r = m.1.word y := by
    rw [unglueWriteLast,macroWord_replaceRegion_fresh (m.extendWords (unglueWords m y)) [v]
      [(.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length),v.2 ++ [(r,true)]),(.inl ω,[(r,false)])] []
      [(r,m.1.length + 2)] (by simp) r (m.1.length + 2)
      List.mem_cons_self (fun h => absurd h fresh)]
    exact word_unglueLetter m iy hone
  have local_ : ∀ c : ℕ → List ℕ, (∀ e ∈ ((m.extendWords (unglueWords m y)).2.1.map Prod.fst).filter
      (fun e => decide (e ∉ ([] : List ℕ))), Valid A.dim (macroWord (m.extendWords (unglueWords m y)) e) (c e)) →
      regionValue A (m.extendWords (unglueWords m y)).1 (macroWord (m.extendWords (unglueWords m y))) [] [v] c =
        1 * regionValue A (m.extendWords (unglueWords m y)).1 (macroWord (unglueWriteLast m v vb J κ ω x y r))
          ([(r,m.1.length + 2)].map Prod.fst)
          [(.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length),v.2 ++ [(r,true)]),(.inl ω,[(r,false)])] c := by
    intro c vc
    rw [one_mul]
    have vo : Valid A.dim (J.tgt (m.1 ++ unglueWords m y)) (v.2.flatMap (portColour c)) := by
      rw [wJ.2,htgt]
      have : ∀ rs : List (ℕ × Bool), (∀ q ∈ rs, q ∈ v.2) →
          Valid A.dim (rs.flatMap (portWord (macroWord m))) (rs.flatMap (portColour c)) := by
        intro rs
        induction rs with
        | nil => intro _; exact List.Forall₂.nil
        | cons q rs ih =>
          intro hrs
          simp only [List.flatMap_cons]
          refine List.rel_append ?_ (ih fun q' hq' => hrs q' (List.mem_cons_of_mem _ hq'))
          have hq := portName q (hrs q List.mem_cons_self)
          have vq := vc q.1 (List.mem_filter.mpr ⟨hq,by simp⟩)
          rw [wordSame q.1 hq] at vq
          obtain ⟨e,bb⟩ := q
          cases bb
          · exact vq
          · exact valid_dualWord_reverse vq
      exact this v.2 fun q hq => hq
    show (([v].map (vertexTensor A (m.1 ++ unglueWords m y) (macroWord (m.extendWords (unglueWords m y))) c)).prod) =
      sumOver A.dim (macroWord (unglueWriteLast m v vb J κ ω x y r) r) (fun l => sumCol A.dim
        (macroWord (unglueWriteLast m v vb J κ ω x y r)) [] (fun c' =>
          ([(.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length),v.2 ++ [(r,true)]),(.inl ω,[(r,false)])].map
            (vertexTensor A (m.1 ++ unglueWords m y) (macroWord (unglueWriteLast m v vb J κ ω x y r)) c')).prod)
          (Function.update c r l))
    rw [rWord]
    have vt : vertexTensor A (m.1 ++ unglueWords m y) (macroWord (m.extendWords (unglueWords m y))) c v =
        (Expr.comp (.tensor vb (.coupon ω x y)) J).eval A (m.1 ++ unglueWords m y) (v.2.flatMap (portColour c)) [] := by
      unfold vertexTensor
      rw [hv]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,sumCol]
    rw [vt,eval_unglueLast A (m.1 ++ unglueWords m y) (z := m.1.length) hcup (by rw [wx,hx]) wz (by rw [wb.1,hb])
      (by rw [wJ.1,wb.2,wy,hsrc]) vo,wy]
    refine sumOver_congr A.dim _ fun l _ => ?_
    show _ = (unglueLast κ x (m.1.length + 1) vb J y m.1.length).eval A (m.1 ++ unglueWords m y)
        ((v.2 ++ [(r,true)]).flatMap (portColour (Function.update c r l))) [] *
      A.coupon ω [] ([(r,false)].flatMap (portWord (macroWord (unglueWriteLast m v vb J κ ω x y r))))
        ([(r,false)].flatMap (portColour (Function.update c r l))) []
    rw [List.flatMap_append,flatMap_portColour_update' avoid]
    simp [portColour,portWord,rWord]
  have val := macroDenote_replaceRegion A (m.extendWords (unglueWords m y)) [v]
    [(.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length),v.2 ++ [(r,true)]),(.inl ω,[(r,false)])] []
    [(r,m.1.length + 2)] 1 sub
    wf₁.names
    (by simp) (by simp) (fun e he h => absurd (by simpa using he : e = r) (fun e' => fresh (e' ▸ h)))
    (by simp)
    (fun w hw p hp => ⟨wf.ports w ((eraseAll_append_perm m.2.2 [v] sub).subset (List.mem_append_left _ hw)) p hp,
      by simp⟩)
    (fun w hw recipe hr => wf₁.recipes w ((eraseAll_append_perm m.2.2 [v] sub).subset (List.mem_append_left _ hw))
      recipe hr) local_
  rw [one_mul,macroDenote_extendWords _ _ wf] at val
  refine ⟨val,?_,?_,rfl,rWord,fun e => ?_,fun e he => ?_⟩
  · refine (m.extendWords (unglueWords m y)).wellFormed_replaceRegion wf₁ [v] _ [] [(r,m.1.length + 2)] sub
      (by simp) (fun e he h => absurd (by simpa using he : e = r) (fun e' => fresh (e' ▸ h))) (by simp) ?_ ?_ ?_
      (by simp only [List.mem_singleton,forall_eq]; show m.1.length + 2 < (m.1 ++ unglueWords m y).length
          rw [len₁]; omega) ?_
    · intro e _ hr'
      have hne : e ≠ r := fun h => hr' (by simp [h])
      simp [portList,List.count_append,Ne.symm hne]
    · intro e he
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at he
      subst he
      have h0 : (v.2.map Prod.fst).count e = 0 := by
        rw [List.count_eq_zero]
        intro hm
        obtain ⟨q,hq,hqe⟩ := List.mem_map.mp hm
        exact avoid q hq hqe
      simp [portList,List.count_append,h0]
    · intro w hw p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · rcases List.mem_append.mp hp with hp | hp
        · exact Or.inl ⟨portName p hp,by simp⟩
        · simp at hp; subst hp; exact Or.inr (by simp)
      · simp at hp; subst hp; exact Or.inr (by simp)
    · intro w hw recipe hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · simp only [Sum.inr.injEq] at hr
        subst hr
        have le : m.1.length ≤ (m.extendWords (unglueWords m y)).1.length := by
          show m.1.length ≤ (m.1 ++ unglueWords m y).length; rw [len₁]; omega
        have lt : m.1.length < (m.extendWords (unglueWords m y)).1.length := by
          show m.1.length < (m.1 ++ unglueWords m y).length; rw [len₁]; omega
        have lt₁ : m.1.length + 1 < (m.extendWords (unglueWords m y)).1.length := by
          show m.1.length + 1 < (m.1 ++ unglueWords m y).length; rw [len₁]; omega
        exact ⟨⟨ib.mono le,lt_of_lt_of_le iy le⟩,⟨iJ.mono le,⟨⟨⟨lt_of_lt_of_le ix le,lt₁⟩,lt⟩,⟨lt,lt⟩⟩⟩⟩
      · simp at hr
  · show (eraseAll m.2.2 [v] ++ _).Perm _
    refine List.Perm.append_right _ ?_
    have := eraseAll_perm [v] hn
    rwa [show v :: Z = [v] ++ Z from rfl,eraseAll_append_left] at this
  · show e ∈ ((m.2.1.filter fun r' : ℕ × ℕ => decide (r'.1 ∉ ([] : List ℕ))) ++ [(r,m.1.length + 2)]).map Prod.fst ↔ _
    simp
  · have hne : e ≠ r := fun h => fresh (h ▸ he)
    show macroWord ((m.extendWords (unglueWords m y)).replaceRegion [v] _ [] [(r,m.1.length + 2)]) e = _
    rw [macroWord_replaceRegion _ _ _ _ _ e (by simp) (by simp [hne]),wordSame e he]

/-- **The ungluing of the first factor keeps the value, well-formedness, the other nodes and the
words** (for Lemma 14.13).
-/
theorem unglueWriteFirst_spec (m : Macro) (wf : m.WellFormed) {v : MacroVertex} {Z : List MacroVertex}
    (hn : m.2.2.Perm (v :: Z)) {va J : Expr} {κ ω x y r : ℕ}
    (hv : v.1 = .inr (.comp (.tensor (.coupon ω x y) va) J))
    (hx : m.1.word x = []) (hsrc : J.src m.1 = m.1.word y ++ va.tgt m.1) (fresh : r ∉ m.2.1.map Prod.fst)
    (hκ : ∀ u t, Valid A.dim (WordNode.dualWord (m.1.word y)) u → Valid A.dim (m.1.word y) t →
      A.coupon κ [] (WordNode.dualWord (m.1.word y) ++ m.1.word y) (u ++ t) [] = if t = u.reverse then 1 else 0)
    (hone : (m.1.word y).length = 1) :
    macroDenote A m = macroDenote A (unglueWriteFirst m v va J κ ω x y r) ∧
      (unglueWriteFirst m v va J κ ω x y r).WellFormed ∧
      (unglueWriteFirst m v va J κ ω x y r).2.2.Perm
        (Z ++ [(.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length),(r,true) :: v.2),(.inl ω,[(r,false)])]) ∧
      (unglueWriteFirst m v va J κ ω x y r).1 = m.1 ++ unglueWords m y ∧
      macroWord (unglueWriteFirst m v va J κ ω x y r) r = m.1.word y ∧
      (∀ e, e ∈ (unglueWriteFirst m v va J κ ω x y r).2.1.map Prod.fst ↔ e ∈ m.2.1.map Prod.fst ∨ e = r) ∧
      ∀ e ∈ m.2.1.map Prod.fst, macroWord (unglueWriteFirst m v va J κ ω x y r) e = macroWord m e := by
  have wf₁ : (m.extendWords (unglueWords m y)).WellFormed := m.wellFormed_extendWords wf _
  have vIn : v ∈ m.2.2 := hn.symm.subset List.mem_cons_self
  have inside := wf.recipes v vIn _ hv
  obtain ⟨⟨⟨ix,iy⟩,ia⟩,iJ⟩ := inside
  have sub : [v].Subperm m.2.2 := (List.sublist_append_left [v] Z).subperm.trans hn.symm.subperm
  have portName : ∀ q ∈ v.2, q.1 ∈ m.2.1.map Prod.fst := fun q hq => wf.ports v vIn q hq
  have avoid : ∀ q ∈ v.2, q.1 ≠ r := fun q hq e => fresh (e ▸ portName q hq)
  obtain ⟨len₁, oldW, wz₀, -, -⟩ := unglueWords_spec m iy
  have wy : (m.1 ++ unglueWords m y).word y = m.1.word y := oldW y iy
  have wx : (m.1 ++ unglueWords m y).word x = m.1.word x := oldW x ix
  have wz : (m.1 ++ unglueWords m y).word m.1.length = WordNode.dualWord ((m.1 ++ unglueWords m y).word y) := by
    rw [wy]; exact wz₀
  have hcup := cupCoupon_unglue A m iy ix hx hκ
  have wa := Expr.words_append m.1 (unglueWords m y) va ia
  have wJ := Expr.words_append m.1 (unglueWords m y) J iJ
  have wordSame : ∀ e ∈ m.2.1.map Prod.fst, macroWord (m.extendWords (unglueWords m y)) e = macroWord m e :=
    fun e he => macroWord_extendWords m wf _ e he
  have rWord : macroWord (unglueWriteFirst m v va J κ ω x y r) r = m.1.word y := by
    rw [unglueWriteFirst,macroWord_replaceRegion_fresh (m.extendWords (unglueWords m y)) [v]
      [(.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length),(r,true) :: v.2),(.inl ω,[(r,false)])] []
      [(r,m.1.length + 2)] (by simp) r (m.1.length + 2)
      List.mem_cons_self (fun h => absurd h fresh)]
    exact word_unglueLetter m iy hone
  have local_ : ∀ c : ℕ → List ℕ, (∀ e ∈ ((m.extendWords (unglueWords m y)).2.1.map Prod.fst).filter
      (fun e => decide (e ∉ ([] : List ℕ))), Valid A.dim (macroWord (m.extendWords (unglueWords m y)) e) (c e)) →
      regionValue A (m.extendWords (unglueWords m y)).1 (macroWord (m.extendWords (unglueWords m y))) [] [v] c =
        1 * regionValue A (m.extendWords (unglueWords m y)).1 (macroWord (unglueWriteFirst m v va J κ ω x y r))
          ([(r,m.1.length + 2)].map Prod.fst)
          [(.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length),(r,true) :: v.2),(.inl ω,[(r,false)])] c := by
    intro c _
    rw [one_mul]
    show (([v].map (vertexTensor A (m.1 ++ unglueWords m y) (macroWord (m.extendWords (unglueWords m y))) c)).prod) =
      sumOver A.dim (macroWord (unglueWriteFirst m v va J κ ω x y r) r) (fun l => sumCol A.dim
        (macroWord (unglueWriteFirst m v va J κ ω x y r)) [] (fun c' =>
          ([(.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length),(r,true) :: v.2),(.inl ω,[(r,false)])].map
            (vertexTensor A (m.1 ++ unglueWords m y) (macroWord (unglueWriteFirst m v va J κ ω x y r)) c')).prod)
          (Function.update c r l))
    rw [rWord]
    have vt : vertexTensor A (m.1 ++ unglueWords m y) (macroWord (m.extendWords (unglueWords m y))) c v =
        (Expr.comp (.tensor (.coupon ω x y) va) J).eval A (m.1 ++ unglueWords m y) (v.2.flatMap (portColour c)) [] := by
      unfold vertexTensor
      rw [hv]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,sumCol]
    rw [vt,eval_unglueFirst A (m.1 ++ unglueWords m y) (z := m.1.length) hcup (by rw [wx,hx]) wz
      (by rw [wJ.1,wa.2,wy,hsrc]),wy]
    refine sumOver_congr A.dim _ fun l _ => ?_
    show _ = (unglueFirst κ x (m.1.length + 1) va J m.1.length).eval A (m.1 ++ unglueWords m y)
        (((r,true) :: v.2).flatMap (portColour (Function.update c r l))) [] *
      A.coupon ω [] ([(r,false)].flatMap (portWord (macroWord (unglueWriteFirst m v va J κ ω x y r))))
        ([(r,false)].flatMap (portColour (Function.update c r l))) []
    rw [List.flatMap_cons,flatMap_portColour_update' avoid]
    simp [portColour,portWord,rWord]
  have val := macroDenote_replaceRegion A (m.extendWords (unglueWords m y)) [v]
    [(.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length),(r,true) :: v.2),(.inl ω,[(r,false)])] []
    [(r,m.1.length + 2)] 1 sub
    wf₁.names
    (by simp) (by simp) (fun e he h => absurd (by simpa using he : e = r) (fun e' => fresh (e' ▸ h)))
    (by simp)
    (fun w hw p hp => ⟨wf.ports w ((eraseAll_append_perm m.2.2 [v] sub).subset (List.mem_append_left _ hw)) p hp,
      by simp⟩)
    (fun w hw recipe hr => wf₁.recipes w ((eraseAll_append_perm m.2.2 [v] sub).subset (List.mem_append_left _ hw))
      recipe hr) local_
  rw [one_mul,macroDenote_extendWords _ _ wf] at val
  refine ⟨val,?_,?_,rfl,rWord,fun e => ?_,fun e he => ?_⟩
  · refine (m.extendWords (unglueWords m y)).wellFormed_replaceRegion wf₁ [v] _ [] [(r,m.1.length + 2)] sub
      (by simp) (fun e he h => absurd (by simpa using he : e = r) (fun e' => fresh (e' ▸ h))) (by simp) ?_ ?_ ?_
      (by simp only [List.mem_singleton,forall_eq]; show m.1.length + 2 < (m.1 ++ unglueWords m y).length
          rw [len₁]; omega) ?_
    · intro e _ hr'
      have hne : e ≠ r := fun h => hr' (by simp [h])
      simp [portList,List.count_append,Ne.symm hne]
    · intro e he
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at he
      subst he
      have h0 : (v.2.map Prod.fst).count e = 0 := by
        rw [List.count_eq_zero]
        intro hm
        obtain ⟨q,hq,hqe⟩ := List.mem_map.mp hm
        exact avoid q hq hqe
      simp [portList,List.count_append,h0]
    · intro w hw p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · rcases List.mem_cons.mp hp with hp | hp
        · subst hp; exact Or.inr (by simp)
        · exact Or.inl ⟨portName p hp,by simp⟩
      · simp at hp; subst hp; exact Or.inr (by simp)
    · intro w hw recipe hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · simp only [Sum.inr.injEq] at hr
        subst hr
        have le : m.1.length ≤ (m.extendWords (unglueWords m y)).1.length := by
          show m.1.length ≤ (m.1 ++ unglueWords m y).length; rw [len₁]; omega
        have lt : m.1.length < (m.extendWords (unglueWords m y)).1.length := by
          show m.1.length < (m.1 ++ unglueWords m y).length; rw [len₁]; omega
        have lt₁ : m.1.length + 1 < (m.extendWords (unglueWords m y)).1.length := by
          show m.1.length + 1 < (m.1 ++ unglueWords m y).length; rw [len₁]; omega
        exact ⟨⟨lt,ia.mono le⟩,⟨⟨⟨⟨lt_of_lt_of_le ix le,lt₁⟩,lt⟩,⟨lt,lt⟩⟩,iJ.mono le⟩⟩
      · simp at hr
  · show (eraseAll m.2.2 [v] ++ _).Perm _
    refine List.Perm.append_right _ ?_
    have := eraseAll_perm [v] hn
    rwa [show v :: Z = [v] ++ Z from rfl,eraseAll_append_left] at this
  · show e ∈ ((m.2.1.filter fun r' : ℕ × ℕ => decide (r'.1 ∉ ([] : List ℕ))) ++ [(r,m.1.length + 2)]).map Prod.fst ↔ _
    simp
  · have hne : e ≠ r := fun h => fresh (h ▸ he)
    show macroWord ((m.extendWords (unglueWords m y)).replaceRegion [v] _ [] [(r,m.1.length + 2)]) e = _
    rw [macroWord_replaceRegion _ _ _ _ _ e (by simp) (by simp [hne]),wordSame e he]

end Spec

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The leg through the genuine current cup is natural** for both strands: it is the identity on valid colourings. -/
theorem natural_cupSnake {ws : WordProgram} {κ e₀ w z : ℕ} (hκ : CupCoupon T.alphabet ws κ e₀ w z) (s : Bool) :
    IsNaturalMap T.alphabet.dim T.q (T.pass s) ((cupSnake κ e₀ w z).src ws) ((cupSnake κ e₀ w z).tgt ws)
      ((cupSnake κ e₀ w z).eval T.alphabet ws) := by
  rw [cupSnake_src ws hκ.1, cupSnake_tgt]
  exact IsNaturalMap.congr_valid (fun y x vy vx => (eval_cupSnake T.alphabet ws hκ vy vx).symm)
    (isNaturalMap_identity (ws.word z))

/-- **The owner with its last factor unglued stays in the owner form** (for Lemma 14.13): the cup is
an open factor and the
map `J ⊗ S`, `S` the leg through the genuine current cup, is natural for both strands. -/
theorem ownerForm_unglueLast {ws : WordProgram} {κ e₀ w : ℕ} {vb J : Expr} {y z : ℕ}
    (hκ : CupCoupon T.alphabet ws κ e₀ w z) (hb : T.OpenFactor ws true vb)
    (nat : ∀ s, IsNaturalMap T.alphabet.dim T.q (T.pass s) (J.src ws) (J.tgt ws) (J.eval T.alphabet ws)) :
    T.OwnerForm ws (unglueLast κ e₀ w vb J y z) := by
  refine ⟨vb,.cup y,.tensor J (cupSnake κ e₀ w z),rfl,hb,Or.inr ⟨y,rfl⟩,fun s => ?_⟩
  have e : (Expr.tensor J (cupSnake κ e₀ w z)).eval T.alphabet ws = fun o i =>
      J.eval T.alphabet ws (o.take (J.tgt ws).length) (i.take (J.src ws).length) *
        (cupSnake κ e₀ w z).eval T.alphabet ws (o.drop (J.tgt ws).length) (i.drop (J.src ws).length) := by
    funext o i
    rw [Expr.eval_tensor_def]
  rw [e]
  exact isNaturalMap_tensor (nat s) (natural_cupSnake hκ s)

/-- **The owner with its first factor unglued stays in the owner form** (for Lemma 14.13). -/
theorem ownerForm_unglueFirst {ws : WordProgram} {κ e₀ w : ℕ} {va J : Expr} {z : ℕ}
    (hκ : CupCoupon T.alphabet ws κ e₀ w z) (ha : T.OpenFactor ws false va)
    (nat : ∀ s, IsNaturalMap T.alphabet.dim T.q (T.pass s) (J.src ws) (J.tgt ws) (J.eval T.alphabet ws)) :
    T.OwnerForm ws (unglueFirst κ e₀ w va J z) := by
  refine ⟨.cup z,va,.tensor (cupSnake κ e₀ w z) J,rfl,Or.inr ⟨z,rfl⟩,ha,fun s => ?_⟩
  have e : (Expr.tensor (cupSnake κ e₀ w z) J).eval T.alphabet ws = fun o i =>
      (cupSnake κ e₀ w z).eval T.alphabet ws (o.take ((cupSnake κ e₀ w z).tgt ws).length)
          (i.take ((cupSnake κ e₀ w z).src ws).length) *
        J.eval T.alphabet ws (o.drop ((cupSnake κ e₀ w z).tgt ws).length)
          (i.drop ((cupSnake κ e₀ w z).src ws).length) := by
    funext o i
    rw [Expr.eval_tensor_def]
  rw [e]
  exact isNaturalMap_tensor (natural_cupSnake hκ s) (nat s)

end ReplayTable

end SymPlGH.Record.Direct
