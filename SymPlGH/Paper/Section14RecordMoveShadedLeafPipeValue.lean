module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipe

/-!
# The values of the pipeline of the shaded doubled leaf (proof of Lemma 14.23, `Boxes`)

Closing a string against its dual item by item, from the inside, is closing the whole string at once
(`closeOut_closeOut`, `slCloseVal_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem sumOver_append_sl {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) (U V : Word) (g : List ℕ → M) :
    sumOver dim (U ++ V) g = sumOver dim U (fun x => sumOver dim V (fun x' => g (x ++ x'))) := by
  induction U generalizing g with
  | nil => rfl
  | cons a U ih =>
    simp only [List.cons_append, sumOver]
    exact Finset.sum_congr rfl fun i _ => ih _

theorem closeOut_tgt_mid (dim : ℕ → ℕ) (x : NVal) {A B B' C : Word} (hx : x.tgt = A ++ (B ++ B') ++ C)
    (hB : B'.length = B.length) : (NVal.closeOut dim A.length B.length x).tgt = A ++ C := by
  simp only [NVal.closeOut, hx]
  rw [show A ++ (B ++ B') ++ C = A ++ (B ++ B' ++ C) by simp, List.take_left' rfl,
    show A ++ (B ++ B' ++ C) = (A ++ B ++ B') ++ C by simp, List.drop_left' (by simp [hB]; omega)]

/-- **Two nested closings are one closing**: closing the inner pair `W₂ W₂'` and then the outer pair `W₁ W₁'`
of a string `Y₁ W₁ W₂ W₂' W₁' Y₂` is closing `W₁ W₂` against `W₂' W₁'` at once. -/
theorem closeOut_closeOut (dim : ℕ → ℕ) (x : NVal) {Y₁ W₁ W₂ W₂' W₁' Y₂ : Word}
    (hx : x.tgt = Y₁ ++ (W₁ ++ W₂) ++ (W₂' ++ W₁') ++ Y₂) (h₂ : W₂'.length = W₂.length)
    (h₁ : W₁'.length = W₁.length) (o i : List ℕ) (ho : Y₁.length ≤ o.length) :
    (NVal.closeOut dim Y₁.length W₁.length (NVal.closeOut dim (Y₁.length + W₁.length) W₂.length x)).f o i =
      (NVal.closeOut dim Y₁.length (W₁.length + W₂.length) x).f o i := by
  have hin : (x.tgt.drop (Y₁.length + W₁.length)).take W₂.length = W₂ := by
    rw [hx]; simp [List.drop_append, List.take_append]
  have hint : (NVal.closeOut dim (Y₁.length + W₁.length) W₂.length x).tgt = Y₁ ++ W₁ ++ W₁' ++ Y₂ := by
    have := closeOut_tgt_mid dim x (A := Y₁ ++ W₁) (B := W₂) (B' := W₂') (C := W₁' ++ Y₂)
      (by rw [hx]; simp) h₂
    rw [List.length_append] at this
    rw [this]; simp
  have hout : ((NVal.closeOut dim (Y₁.length + W₁.length) W₂.length x).tgt.drop Y₁.length).take W₁.length = W₁ := by
    rw [hint]; simp [List.drop_append, List.take_append]
  have hall : (x.tgt.drop Y₁.length).take (W₁.length + W₂.length) = W₁ ++ W₂ := by
    rw [hx]; simp [List.drop_append, List.take_append]
  show sumOver dim (((NVal.closeOut dim (Y₁.length + W₁.length) W₂.length x).tgt.drop Y₁.length).take W₁.length)
      (fun u => (NVal.closeOut dim (Y₁.length + W₁.length) W₂.length x).f (o.take Y₁.length ++ u ++ u.reverse ++
        o.drop Y₁.length) i) =
    sumOver dim ((x.tgt.drop Y₁.length).take (W₁.length + W₂.length))
      (fun u => x.f (o.take Y₁.length ++ u ++ u.reverse ++ o.drop Y₁.length) i)
  rw [hout, hall, sumOver_append_sl]
  refine sumOver_congr dim W₁ fun u₁ hu₁ => ?_
  have lu₁ : u₁.length = W₁.length := valid_length hu₁
  show sumOver dim ((x.tgt.drop (Y₁.length + W₁.length)).take W₂.length) _ = _
  rw [hin]
  refine sumOver_congr dim W₂ fun u₂ _ => ?_
  have e₁ : (o.take Y₁.length ++ u₁ ++ u₁.reverse ++ o.drop Y₁.length).take (Y₁.length + W₁.length) =
      o.take Y₁.length ++ u₁ := by
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (o.take _) u₁]
    rw [List.take_append_of_le_length (by simp [lu₁]; omega)]
    simp [lu₁, ho]
  have e₂ : (o.take Y₁.length ++ u₁ ++ u₁.reverse ++ o.drop Y₁.length).drop (Y₁.length + W₁.length) =
      u₁.reverse ++ o.drop Y₁.length := by
    rw [List.append_assoc, show o.take Y₁.length ++ u₁ ++ (u₁.reverse ++ o.drop Y₁.length) =
      (o.take Y₁.length ++ u₁) ++ (u₁.reverse ++ o.drop Y₁.length) from rfl, List.drop_left' (by simp [lu₁]; omega)]
  rw [e₁, e₂]
  simp [List.reverse_append, List.append_assoc]

theorem slCloseVal_eq (dim : ℕ → ℕ) (ws : WordProgram) (i₀ : ℕ) :
    ∀ (l : List (ℕ × Bool)) (V : NVal) {Y₁ Y₂ : Word}, Y₁.length = i₀ →
      V.tgt = Y₁ ++ (WordNode.dualWord (itemsString ws l) ++ itemsString ws l) ++ Y₂ →
      ∀ o i, i₀ ≤ o.length →
        (slCloseVal dim ws i₀ l V).f o i = (NVal.closeOut dim i₀ (itemsString ws l).length V).f o i
  | [], V, Y₁, Y₂, hY, hV, o, i, ho => by
    simp only [slCloseVal, itemsString, List.flatMap_nil, List.length_nil]
    simp [NVal.closeOut, sumOver]
  | x :: xs, V, Y₁, Y₂, hY, hV, o, i, ho => by
    simp only [slCloseVal]
    set c := crossWord ws x.1 x.2
    set S := itemsString ws xs
    have hS : itemsString ws (x :: xs) = c ++ S := by simp [itemsString, c, S]
    have hV' : V.tgt = Y₁ ++ (WordNode.dualWord S ++ WordNode.dualWord c) ++ (c ++ S) ++ Y₂ := by
      rw [hV, hS, dualWord_append_sl]; simp [List.append_assoc]
    have hlen : (WordNode.dualWord S).length = S.length := length_dualWord' _
    have hlc : (WordNode.dualWord c).length = c.length := length_dualWord' _
    have htin : (NVal.closeOut dim (i₀ + S.length) c.length V).tgt =
        Y₁ ++ (WordNode.dualWord S ++ S) ++ Y₂ := by
      have := closeOut_tgt_mid dim V (A := Y₁ ++ WordNode.dualWord S) (B := WordNode.dualWord c) (B' := c)
        (C := S ++ Y₂) (by rw [hV']; simp) hlc.symm
      rw [List.length_append, hY, hlen, hlc] at this
      rw [this]; simp
    rw [slCloseVal_eq dim ws i₀ xs _ hY htin o i ho]
    have key := closeOut_closeOut dim V (Y₁ := Y₁) (W₁ := WordNode.dualWord S) (W₂ := WordNode.dualWord c)
      (W₂' := c) (W₁' := S) (Y₂ := Y₂) hV' hlc.symm hlen.symm o i (by omega)
    rw [hlen, hlc, hY] at key
    rw [key, hS, List.length_append, Nat.add_comm c.length]

/-! ## The content of `W` away from the final digon -/

section Chain

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem tensor_f_append (x y : NVal) (a b : List ℕ) (ha : a.length = x.tgt.length) :
    (x.tensor y).f (a ++ b) [] = x.f a [] * y.f b [] := by
  show x.f ((a ++ b).take x.tgt.length) ([].take x.src.length) * y.f ((a ++ b).drop x.tgt.length) ([].drop x.src.length) = _
  rw [List.take_left' ha, List.drop_left' ha, List.take_nil, List.drop_nil]

/-- **The content of `W` before the closings of the removed crossings, away from the final digon** (proof of Lemma
14.23): the content `R` on `S_Y Z` with `Z S_Y = S_A S_V S_H S_ρ`, rotated by the items `Y` and `A`, with the closed
tree retired against the block `V` and rotated by the items `H`, is in the pipeline on `S_ρ S_A C' S_H`, and at
`ρ a c h` it reads the sum over `u` (on `S_V^∨`) of `R` at the rotation of `a u^r h ρ` by `|Z|` times the box with its
cups at `c u`. -/
theorem sl_chain_nonfinal (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) {rf₀ : Record × BVForm} (h₀ : PipeOK K Kt letters bank Gen rf₀)
    {ws : WordProgram} (hws : rf₀.1.program = ws)
    (Y A H ρ V : List (ℕ × Bool))
    (hnodes : ∀ x ∈ Y ++ A ++ H ++ ρ ++ V, x.1 < ws.length) {Z : Word}
    (hT₀ : (rfVal K rf₀).tgt = itemsString ws Y ++ Z)
    (hZ : Z ++ itemsString ws Y = itemsString ws A ++ itemsString ws V ++
      itemsString ws H ++ itemsString ws ρ)
    (ht : t.NodesBelow ws.length) (hN : bank s N)
    (hsrc : (K.detached t ws N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t ws N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t ws N)))
    (hfit : SlCupsFit ws (slStubCups ws t₀ stubs) (K.detached t ws N).tgt)
    (hc₀ : ∀ x ∈ t₀.contour, x.1 < ws.length)
    {C' : Word} (hC : C'.length = slLetters ws t₀.contour - slLetters ws V)
    (hTb : slCupTgt ws (slStubCups ws t₀ stubs) (K.detached t ws N).tgt =
      C' ++ WordNode.dualWord (itemsString ws V))
    (hc₀' : ∀ x ∈ t₀.clearStubs.contour, x.1 < ws.length)
    (hDet : (K.detached t ws N).tgt = WordNode.dualWord (itemsString ws t₀.clearStubs.contour))
    (hU : t.isEmptyEquality = true → (K.detached t ws N).tgt = []) (cf : Option (List (ℕ × Bool)))
    (hcf : ∀ C, cf = some C → (∀ x ∈ C, x.1 < ws.length) ∧ itemsString ws C = C') :
    let nX := (itemsString ws H ++ itemsString ws ρ ++ itemsString ws A).length
    let rf₂ := slRotItems ops A (slRotItems ops Y rf₀)
    let rf₄ := slRotItems ops H (slRetire ops scale s t t₀ N stubs V nX cf rf₂)
    PipeOK K Kt letters bank Gen rf₄ ∧ rf₀.1.Extends rf₄.1 ∧
      (rfVal K rf₄).tgt = itemsString ws ρ ++ itemsString ws A ++ C' ++ itemsString ws H ∧
      ∀ ρl al cl hl : List ℕ, ρl.length = (itemsString ws ρ).length → al.length = (itemsString ws A).length →
        cl.length = C'.length → hl.length = (itemsString ws H).length → Valid K.A.dim C' cl →
        (rfVal K (slRotItems ops H (slRetire ops scale s t t₀ N stubs V
          (itemsString ws H ++ itemsString ws ρ ++ itemsString ws A).length cf
            (slRotItems ops A (slRotItems ops Y rf₀))))).f (ρl ++ al ++ cl ++ hl) [] =
          sumOver K.A.dim (WordNode.dualWord (itemsString ws V)) fun u =>
            (rfVal K rf₀).f ((al ++ u.reverse ++ hl ++ ρl).rotate Z.length) [] *
              (slCupVal K.A.dim ws (slStubCups ws t₀ stubs) (slBoxOfVal K ops scale t ws N)).f (cl ++ u) [] := by
  subst hws
  set ws := rf₀.1.program with hws
  have hwl : ws.length = rf₀.1.program.length := rfl
  set nX := (itemsString ws H ++ itemsString ws ρ ++ itemsString ws A).length with hnX
  set rf₂ := slRotItems ops A (slRotItems ops Y rf₀) with hrf₂
  have hn : ∀ (L : List (ℕ × Bool)), (∀ x ∈ L, x ∈ Y ++ A ++ H ++ ρ ++ V) → ∀ x ∈ L, x.1 < ws.length :=
    fun L hL x hx => hnodes x (hL x hx)
  have nY := hn Y (by intro x hx; simp [hx])
  have nA := hn A (by intro x hx; simp [hx])
  have nH := hn H (by intro x hx; simp [hx])
  have nρ := hn ρ (by intro x hx; simp [hx])
  have nV := hn V (by intro x hx; simp [hx])
  -- rotation by Y
  obtain ⟨h₁, he₁, ht₁, hv₁⟩ := slRotItems_spec hK hdim PL ops M hbl Y h₀ nY hT₀
  set rf₁ := slRotItems ops Y rf₀ with hrf₁
  obtain ⟨⟨m₁, hm₁⟩, -⟩ := id he₁
  have g₁ : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → itemsString rf₁.1.program L = itemsString ws L :=
    fun L hL => by rw [hm₁]; exact itemsString_grow_sl _ _ L hL
  -- rotation by A
  have ht₁' : (rfVal K rf₁).tgt = itemsString rf₁.1.program A ++
      (itemsString ws V ++ itemsString ws H ++ itemsString ws ρ) := by
    rw [ht₁, hZ, g₁ A nA]; simp [List.append_assoc]
  have nA₁ : ∀ x ∈ A, x.1 < rf₁.1.program.length := fun x hx => by
    rw [hm₁, List.length_append]; have := nA x hx; omega
  obtain ⟨h₂, he₂, ht₂, hv₂⟩ := slRotItems_spec hK hdim PL ops M hbl A h₁ nA₁ ht₁'
  obtain ⟨⟨m₂, hm₂⟩, -⟩ := Record.Extends.trans' he₁ he₂
  have g₂ : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → itemsString rf₂.1.program L = itemsString ws L :=
    fun L hL => by rw [hm₂]; exact itemsString_grow_sl _ _ L hL
  have hpl : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → ∀ x ∈ L, x.1 < rf₂.1.program.length :=
    fun L hL x hx => by rw [hm₂, List.length_append]; have := hL x hx; omega
  -- the box on the program of rf₂
  have hB₀ : Backward ws := h₀.backward
  have hdet : K.detached t rf₂.1.program N = K.detached t ws N := by rw [hm₂]; exact hK t ws m₂ N hB₀ ht
  have hlet : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → slLetters rf₂.1.program L = slLetters ws L :=
    fun L hL => by unfold slLetters; rw [g₂ L hL]
  have hstub : slStubCups rf₂.1.program t₀ stubs = slStubCups ws t₀ stubs := by
    unfold slStubCups
    simp only
    congr 1
    funext x
    rw [hlet _ fun y hy => hc₀ y (List.mem_of_mem_drop hy)]
  have hcn := slCupsFit_nodes _ _ _ hfit
  have hfit₂ : SlCupsFit rf₂.1.program (slStubCups rf₂.1.program t₀ stubs) (K.detached t rf₂.1.program N).tgt := by
    rw [hstub, hdet, hm₂]; exact slCupsFit_grow _ _ _ _ hfit
  have hTb₂ : slCupTgt rf₂.1.program (slStubCups rf₂.1.program t₀ stubs) (K.detached t rf₂.1.program N).tgt =
      C' ++ WordNode.dualWord (itemsString rf₂.1.program V) := by
    rw [hstub, hdet, hm₂, slCupTgt_grow _ _ _ _ hcn, itemsString_grow_sl _ _ V nV]; exact hTb
  have hC₂ : C'.length = slLetters rf₂.1.program t₀.contour - slLetters rf₂.1.program V := by
    rw [hlet _ hc₀, hlet V nV]; exact hC
  have hT₂ : (rfVal K rf₂).tgt = itemsString rf₂.1.program V ++
      (itemsString ws H ++ itemsString ws ρ ++ itemsString ws A) := by
    rw [ht₂, g₁ A nA, g₂ V nV]; simp [List.append_assoc]
  have ht₂' : t.NodesBelow rf₂.1.program.length := RTree.nodesBelow_le (by rw [hm₂]; simp; omega) t ht
  have hDet₂ : (K.detached t rf₂.1.program N).tgt =
      WordNode.dualWord (itemsString rf₂.1.program t₀.clearStubs.contour) := by
    rw [hdet, g₂ _ hc₀']; exact hDet
  obtain ⟨h₃, he₃, ht₃, P, V', B, Rot, -, -, hIS', hBt', hBv', hRt, hRot, hv₃⟩ := slRetire_spec hK hdim PL ops M hbl
    scale s t t₀ N stubs V nX cf h₂ ht₂' hN (by rw [hdet]; exact hsrc) (by rw [hdet]; exact hnat)
    (by rw [hdet]; exact hgen) hfit₂ (hpl V nV) (hpl _ hc₀') hT₂ rfl hC₂ hTb₂ hDet₂ (fun h => by rw [hdet]; exact hU h)
    (fun C hC => ⟨hpl _ (hcf C hC).1, by rw [g₂ _ (hcf C hC).1]; exact (hcf C hC).2⟩)
  set rf₃ := slRetire ops scale s t t₀ N stubs V nX cf rf₂ with hrf₃
  obtain ⟨⟨m₃, hm₃⟩, -⟩ := Record.Extends.trans' (Record.Extends.trans' he₁ he₂) he₃
  have g₃ : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → itemsString rf₃.1.program L = itemsString ws L :=
    fun L hL => by rw [hm₃]; exact itemsString_grow_sl _ _ L hL
  have nH₃ : ∀ x ∈ H, x.1 < rf₃.1.program.length := fun x hx => by
    rw [hm₃, List.length_append]; have := nH x hx; omega
  have ht₃' : (rfVal K rf₃).tgt = itemsString rf₃.1.program H ++ (itemsString ws ρ ++ itemsString ws A ++ C') := by
    rw [ht₃, g₃ H nH]; simp [List.append_assoc]
  obtain ⟨h₄, he₄, ht₄, hv₄⟩ := slRotItems_spec hK hdim PL ops M hbl H h₃ nH₃ ht₃'
  refine ⟨h₄, Record.Extends.trans' (Record.Extends.trans' (Record.Extends.trans' he₁ he₂) he₃) he₄, ?_, ?_⟩
  · rw [ht₄, g₃ H nH]
  intro ρl al cl hl lρ la lc lh hcl
  -- the last rotation
  have e₄ := hv₄ hl (ρl ++ al ++ cl) [] (by rw [g₃ H nH]; exact lh) (by simp [lρ, la, lc])
  rw [List.append_assoc (ρl ++ al) cl hl, show ρl ++ al ++ (cl ++ hl) = ρl ++ al ++ cl ++ hl by simp] at e₄
  show (rfVal K (slRotItems ops H rf₃)).f (ρl ++ al ++ cl ++ hl) [] = _
  rw [e₄, hv₃]
  -- the closings
  set o := hl ++ (ρl ++ al ++ cl) with ho
  have hXC : ((itemsString ws H ++ itemsString ws ρ ++ itemsString ws A) ++ C').length =
      nX + (slLetters rf₂.1.program t₀.contour - slLetters rf₂.1.program V) := by
    rw [List.length_append, hC₂]
  have hlo : o.length = nX + (slLetters rf₂.1.program t₀.contour - slLetters rf₂.1.program V) := by
    rw [← hXC]; simp [o, lρ, la, lc, lh]; try omega
  rw [slCloseVal_eq K.A.dim P _ V' Rot hXC (by rw [hIS', hRt, List.append_nil]) o [] (by omega)]
  show sumOver K.A.dim ((Rot.tgt.drop _).take _) _ = _
  have hwin : (Rot.tgt.drop (nX + (slLetters rf₂.1.program t₀.contour - slLetters rf₂.1.program V))).take
      (itemsString P V').length = WordNode.dualWord (itemsString ws V) := by
    rw [hIS', hRt, ← hXC, List.drop_left, List.take_left' (length_dualWord' _), g₂ V nV]
  rw [hwin]
  have g₂V : itemsString (slRotItems ops A rf₁).1.program V = itemsString ws V := g₂ V nV
  have hwY : itemsString ws Y = itemsString rf₀.1.program Y := rfl
  have hdet' : K.detached t (slRotItems ops A rf₁).1.program N = K.detached t ws N := hdet
  have hstub' : slStubCups (slRotItems ops A rf₁).1.program t₀ stubs = slStubCups ws t₀ stubs := hstub
  have hm₂' : (slRotItems ops A rf₁).1.program = rf₀.1.program ++ m₂ := hm₂
  refine sumOver_congr K.A.dim _ fun u hu => ?_
  have lu : u.length = (itemsString ws V).length := by rw [valid_length hu, length_dualWord']
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
  have e₃ := hRot u.reverse (o ++ u) [] (by rw [List.length_reverse, g₂ V nV]; exact lu)
    (by simp [o, lρ, la, lc, lh, lu, g₂V]; omega)
  rw [show o ++ u ++ u.reverse = (o ++ u) ++ u.reverse from rfl, e₃]
  have hl₂ : (u.reverse ++ (hl ++ (ρl ++ al))).length = (rfVal K rf₂).tgt.length := by
    rw [hT₂, g₂ V nV]; simp [lu, lρ, la, lh]; try omega
  rw [show u.reverse ++ (o ++ u) = (u.reverse ++ (hl ++ (ρl ++ al))) ++ (cl ++ u) by simp [o],
    tensor_f_append _ _ _ _ hl₂]
  congr 1
  · -- the rotations by A and by Y
    have e₂ := hv₂ al (u.reverse ++ hl ++ ρl) [] (by rw [g₁ A nA]; exact la)
      (by simp [lu, lh, lρ])
    rw [show u.reverse ++ (hl ++ (ρl ++ al)) = u.reverse ++ hl ++ ρl ++ al by simp, e₂]
    set L := al ++ (u.reverse ++ hl ++ ρl) with hL
    have hLl : L.length = Z.length + (itemsString ws Y).length := by
      have := congrArg List.length hZ
      simp only [List.length_append] at this
      simp [hL, lu, lh, lρ, la, hwY] at this ⊢; omega
    have e₁ := hv₁ (L.drop Z.length) (L.take Z.length) [] (by simp [hLl, hwY])
      (by simp; omega)
    rw [List.take_append_drop] at e₁
    rw [show al ++ u.reverse ++ hl ++ ρl = L by simp [hL], List.rotate_eq_drop_append_take (by omega), ← e₁]
  · rw [hBv' (cl ++ u) (by rw [hBt', g₂ V nV]; exact List.rel_append hcl hu)]
    rw [show slBoxOfVal K ops scale t (slRotItems ops A rf₁).1.program N = slBoxOfVal K ops scale t ws N by
      unfold slBoxOfVal slBoxVal; rw [hdet'], hstub', hm₂', slCupVal_grow _ _ _ _ _ hcn]

/-- **The content of `W` after the retirement of the closed tree of the leaf** (proof of Lemma 14.23): the content
`R` on `S_Y Z` with `Z S_Y = S_A S_V S_H S_ρ`, rotated by the items `Y` and `A`, with the closed tree retired against
the block `V`, is in the pipeline on `S_H S_ρ S_A C'`, and at `h ρ a c` it reads the sum over `u` (on `S_V^∨`) of `R`
at the rotation of `a u^r h ρ` by `|Z|` times the box with its cups at `c u`. -/
theorem sl_chain_head (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) {rf₀ : Record × BVForm} (h₀ : PipeOK K Kt letters bank Gen rf₀)
    {ws : WordProgram} (hws : rf₀.1.program = ws)
    (Y A H ρ V : List (ℕ × Bool))
    (hnodes : ∀ x ∈ Y ++ A ++ H ++ ρ ++ V, x.1 < ws.length) {Z : Word}
    (hT₀ : (rfVal K rf₀).tgt = itemsString ws Y ++ Z)
    (hZ : Z ++ itemsString ws Y = itemsString ws A ++ itemsString ws V ++
      itemsString ws H ++ itemsString ws ρ)
    (ht : t.NodesBelow ws.length) (hN : bank s N)
    (hsrc : (K.detached t ws N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t ws N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t ws N)))
    (hfit : SlCupsFit ws (slStubCups ws t₀ stubs) (K.detached t ws N).tgt)
    (hc₀ : ∀ x ∈ t₀.contour, x.1 < ws.length)
    {C' : Word} (hC : C'.length = slLetters ws t₀.contour - slLetters ws V)
    (hTb : slCupTgt ws (slStubCups ws t₀ stubs) (K.detached t ws N).tgt =
      C' ++ WordNode.dualWord (itemsString ws V))
    (hc₀' : ∀ x ∈ t₀.clearStubs.contour, x.1 < ws.length)
    (hDet : (K.detached t ws N).tgt = WordNode.dualWord (itemsString ws t₀.clearStubs.contour))
    (hU : t.isEmptyEquality = true → (K.detached t ws N).tgt = []) (cf : Option (List (ℕ × Bool)))
    (hcf : ∀ C, cf = some C → (∀ x ∈ C, x.1 < ws.length) ∧ itemsString ws C = C') :
    let nX := (itemsString ws H ++ itemsString ws ρ ++ itemsString ws A).length
    let rf₂ := slRotItems ops A (slRotItems ops Y rf₀)
    let rf₃ := slRetire ops scale s t t₀ N stubs V nX cf rf₂
    PipeOK K Kt letters bank Gen rf₃ ∧ rf₀.1.Extends rf₃.1 ∧
      (rfVal K rf₃).tgt = itemsString ws H ++ itemsString ws ρ ++ itemsString ws A ++ C' ∧
      ∀ ρl al cl hl : List ℕ, ρl.length = (itemsString ws ρ).length → al.length = (itemsString ws A).length →
        cl.length = C'.length → hl.length = (itemsString ws H).length → Valid K.A.dim C' cl →
        (rfVal K rf₃).f (hl ++ ρl ++ al ++ cl) [] =
          sumOver K.A.dim (WordNode.dualWord (itemsString ws V)) fun u =>
            (rfVal K rf₀).f ((al ++ u.reverse ++ hl ++ ρl).rotate Z.length) [] *
              (slCupVal K.A.dim ws (slStubCups ws t₀ stubs) (slBoxOfVal K ops scale t ws N)).f (cl ++ u) [] := by
  subst hws
  set ws := rf₀.1.program with hws
  have hwl : ws.length = rf₀.1.program.length := rfl
  set nX := (itemsString ws H ++ itemsString ws ρ ++ itemsString ws A).length with hnX
  set rf₂ := slRotItems ops A (slRotItems ops Y rf₀) with hrf₂
  have hn : ∀ (L : List (ℕ × Bool)), (∀ x ∈ L, x ∈ Y ++ A ++ H ++ ρ ++ V) → ∀ x ∈ L, x.1 < ws.length :=
    fun L hL x hx => hnodes x (hL x hx)
  have nY := hn Y (by intro x hx; simp [hx])
  have nA := hn A (by intro x hx; simp [hx])
  have nH := hn H (by intro x hx; simp [hx])
  have nρ := hn ρ (by intro x hx; simp [hx])
  have nV := hn V (by intro x hx; simp [hx])
  -- rotation by Y
  obtain ⟨h₁, he₁, ht₁, hv₁⟩ := slRotItems_spec hK hdim PL ops M hbl Y h₀ nY hT₀
  set rf₁ := slRotItems ops Y rf₀ with hrf₁
  obtain ⟨⟨m₁, hm₁⟩, -⟩ := id he₁
  have g₁ : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → itemsString rf₁.1.program L = itemsString ws L :=
    fun L hL => by rw [hm₁]; exact itemsString_grow_sl _ _ L hL
  -- rotation by A
  have ht₁' : (rfVal K rf₁).tgt = itemsString rf₁.1.program A ++
      (itemsString ws V ++ itemsString ws H ++ itemsString ws ρ) := by
    rw [ht₁, hZ, g₁ A nA]; simp [List.append_assoc]
  have nA₁ : ∀ x ∈ A, x.1 < rf₁.1.program.length := fun x hx => by
    rw [hm₁, List.length_append]; have := nA x hx; omega
  obtain ⟨h₂, he₂, ht₂, hv₂⟩ := slRotItems_spec hK hdim PL ops M hbl A h₁ nA₁ ht₁'
  obtain ⟨⟨m₂, hm₂⟩, -⟩ := Record.Extends.trans' he₁ he₂
  have g₂ : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → itemsString rf₂.1.program L = itemsString ws L :=
    fun L hL => by rw [hm₂]; exact itemsString_grow_sl _ _ L hL
  have hpl : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → ∀ x ∈ L, x.1 < rf₂.1.program.length :=
    fun L hL x hx => by rw [hm₂, List.length_append]; have := hL x hx; omega
  -- the box on the program of rf₂
  have hB₀ : Backward ws := h₀.backward
  have hdet : K.detached t rf₂.1.program N = K.detached t ws N := by rw [hm₂]; exact hK t ws m₂ N hB₀ ht
  have hlet : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → slLetters rf₂.1.program L = slLetters ws L :=
    fun L hL => by unfold slLetters; rw [g₂ L hL]
  have hstub : slStubCups rf₂.1.program t₀ stubs = slStubCups ws t₀ stubs := by
    unfold slStubCups
    simp only
    congr 1
    funext x
    rw [hlet _ fun y hy => hc₀ y (List.mem_of_mem_drop hy)]
  have hcn := slCupsFit_nodes _ _ _ hfit
  have hfit₂ : SlCupsFit rf₂.1.program (slStubCups rf₂.1.program t₀ stubs) (K.detached t rf₂.1.program N).tgt := by
    rw [hstub, hdet, hm₂]; exact slCupsFit_grow _ _ _ _ hfit
  have hTb₂ : slCupTgt rf₂.1.program (slStubCups rf₂.1.program t₀ stubs) (K.detached t rf₂.1.program N).tgt =
      C' ++ WordNode.dualWord (itemsString rf₂.1.program V) := by
    rw [hstub, hdet, hm₂, slCupTgt_grow _ _ _ _ hcn, itemsString_grow_sl _ _ V nV]; exact hTb
  have hC₂ : C'.length = slLetters rf₂.1.program t₀.contour - slLetters rf₂.1.program V := by
    rw [hlet _ hc₀, hlet V nV]; exact hC
  have hT₂ : (rfVal K rf₂).tgt = itemsString rf₂.1.program V ++
      (itemsString ws H ++ itemsString ws ρ ++ itemsString ws A) := by
    rw [ht₂, g₁ A nA, g₂ V nV]; simp [List.append_assoc]
  have ht₂' : t.NodesBelow rf₂.1.program.length := RTree.nodesBelow_le (by rw [hm₂]; simp; omega) t ht
  have hDet₂ : (K.detached t rf₂.1.program N).tgt =
      WordNode.dualWord (itemsString rf₂.1.program t₀.clearStubs.contour) := by
    rw [hdet, g₂ _ hc₀']; exact hDet
  obtain ⟨h₃, he₃, ht₃, P, V', B, Rot, -, -, hIS', hBt', hBv', hRt, hRot, hv₃⟩ := slRetire_spec hK hdim PL ops M hbl
    scale s t t₀ N stubs V nX cf h₂ ht₂' hN (by rw [hdet]; exact hsrc) (by rw [hdet]; exact hnat)
    (by rw [hdet]; exact hgen) hfit₂ (hpl V nV) (hpl _ hc₀') hT₂ rfl hC₂ hTb₂ hDet₂ (fun h => by rw [hdet]; exact hU h)
    (fun C hC => ⟨hpl _ (hcf C hC).1, by rw [g₂ _ (hcf C hC).1]; exact (hcf C hC).2⟩)
  set rf₃ := slRetire ops scale s t t₀ N stubs V nX cf rf₂ with hrf₃
  obtain ⟨⟨m₃, hm₃⟩, -⟩ := Record.Extends.trans' (Record.Extends.trans' he₁ he₂) he₃
  refine ⟨h₃, Record.Extends.trans' (Record.Extends.trans' he₁ he₂) he₃, ?_, ?_⟩
  · rw [ht₃]
  intro ρl al cl hl lρ la lc lh hcl
  rw [hv₃]
  -- the closings
  set o := hl ++ ρl ++ al ++ cl with ho
  have hXC : ((itemsString ws H ++ itemsString ws ρ ++ itemsString ws A) ++ C').length =
      nX + (slLetters rf₂.1.program t₀.contour - slLetters rf₂.1.program V) := by
    rw [List.length_append, hC₂]
  have hlo : o.length = nX + (slLetters rf₂.1.program t₀.contour - slLetters rf₂.1.program V) := by
    rw [← hXC]; simp [o, lρ, la, lc, lh]; try omega
  rw [slCloseVal_eq K.A.dim P _ V' Rot hXC (by rw [hIS', hRt, List.append_nil]) o [] (by omega)]
  show sumOver K.A.dim ((Rot.tgt.drop _).take _) _ = _
  have hwin : (Rot.tgt.drop (nX + (slLetters rf₂.1.program t₀.contour - slLetters rf₂.1.program V))).take
      (itemsString P V').length = WordNode.dualWord (itemsString ws V) := by
    rw [hIS', hRt, ← hXC, List.drop_left, List.take_left' (length_dualWord' _), g₂ V nV]
  rw [hwin]
  have g₂V : itemsString (slRotItems ops A rf₁).1.program V = itemsString ws V := g₂ V nV
  have hwY : itemsString ws Y = itemsString rf₀.1.program Y := rfl
  have hdet' : K.detached t (slRotItems ops A rf₁).1.program N = K.detached t ws N := hdet
  have hstub' : slStubCups (slRotItems ops A rf₁).1.program t₀ stubs = slStubCups ws t₀ stubs := hstub
  have hm₂' : (slRotItems ops A rf₁).1.program = rf₀.1.program ++ m₂ := hm₂
  refine sumOver_congr K.A.dim _ fun u hu => ?_
  have lu : u.length = (itemsString ws V).length := by rw [valid_length hu, length_dualWord']
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
  have e₃ := hRot u.reverse (o ++ u) [] (by rw [List.length_reverse, g₂ V nV]; exact lu)
    (by simp [o, lρ, la, lc, lh, lu, g₂V]; omega)
  rw [show o ++ u ++ u.reverse = (o ++ u) ++ u.reverse from rfl, e₃]
  have hl₂ : (u.reverse ++ (hl ++ (ρl ++ al))).length = (rfVal K rf₂).tgt.length := by
    rw [hT₂, g₂ V nV]; simp [lu, lρ, la, lh]; try omega
  rw [show u.reverse ++ (o ++ u) = (u.reverse ++ (hl ++ (ρl ++ al))) ++ (cl ++ u) by simp [o, List.append_assoc],
    tensor_f_append _ _ _ _ hl₂]
  congr 1
  · -- the rotations by A and by Y
    have e₂ := hv₂ al (u.reverse ++ hl ++ ρl) [] (by rw [g₁ A nA]; exact la)
      (by simp [lu, lh, lρ])
    rw [show u.reverse ++ (hl ++ (ρl ++ al)) = u.reverse ++ hl ++ ρl ++ al by simp, e₂]
    set L := al ++ (u.reverse ++ hl ++ ρl) with hL
    have hLl : L.length = Z.length + (itemsString ws Y).length := by
      have := congrArg List.length hZ
      simp only [List.length_append] at this
      simp [hL, lu, lh, lρ, la, hwY] at this ⊢; omega
    have e₁ := hv₁ (L.drop Z.length) (L.take Z.length) [] (by simp [hLl, hwY])
      (by simp; omega)
    rw [List.take_append_drop] at e₁
    rw [show al ++ u.reverse ++ hl ++ ρl = L by simp [hL], List.rotate_eq_drop_append_take (by omega), ← e₁]
  · rw [hBv' (cl ++ u) (by rw [hBt', g₂ V nV]; exact List.rel_append hcl hu)]
    rw [show slBoxOfVal K ops scale t (slRotItems ops A rf₁).1.program N = slBoxOfVal K ops scale t ws N by
      unfold slBoxOfVal slBoxVal; rw [hdet'], hstub', hm₂', slCupVal_grow _ _ _ _ _ hcn]

/-- **The retirement that closes the whole string** (the final digon): for a content in the pipeline on the string
`S` of the block `V` on a program extending `ws`, and a box whose string after its cups is `S^∨`, the content after
the retirement is in the pipeline on the empty string and reads the sum over `u` (on `S^∨`) of the content at `u^r`
times the box with its cups at `u`. -/
theorem slRetire_closed_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) {rf : Record × BVForm}
    (h : PipeOK K Kt letters bank Gen rf) {ws more : WordProgram} (hws : rf.1.program = ws ++ more)
    (hB : Backward ws) (ht : t.NodesBelow ws.length) (hN : bank s N)
    (hsrc : (K.detached t ws N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t ws N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t ws N)))
    (hfit : SlCupsFit ws (slStubCups ws t₀ stubs) (K.detached t ws N).tgt)
    (hc₀ : ∀ x ∈ t₀.contour, x.1 < ws.length) (hV : ∀ x ∈ V, x.1 < ws.length)
    (hT : (rfVal K rf).tgt = itemsString ws V) (hC : slLetters ws t₀.contour - slLetters ws V = 0)
    (hTb : slCupTgt ws (slStubCups ws t₀ stubs) (K.detached t ws N).tgt = WordNode.dualWord (itemsString ws V))
    (hc₀' : ∀ x ∈ t₀.clearStubs.contour, x.1 < ws.length)
    (hDet : (K.detached t ws N).tgt = WordNode.dualWord (itemsString ws t₀.clearStubs.contour))
    (hU : t.isEmptyEquality = true → (K.detached t ws N).tgt = []) :
    PipeOK K Kt letters bank Gen (slRetire ops scale s t t₀ N stubs V 0 none rf) ∧
      rf.1.Extends (slRetire ops scale s t t₀ N stubs V 0 none rf).1 ∧
      (rfVal K (slRetire ops scale s t t₀ N stubs V 0 none rf)).tgt = [] ∧
      (rfVal K (slRetire ops scale s t t₀ N stubs V 0 none rf)).f [] [] =
        sumOver K.A.dim (WordNode.dualWord (itemsString ws V)) fun u =>
          (rfVal K rf).f u.reverse [] *
            (slCupVal K.A.dim ws (slStubCups ws t₀ stubs) (slBoxOfVal K ops scale t ws N)).f u [] := by
  have hlet : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → slLetters rf.1.program L = slLetters ws L :=
    fun L hL => by unfold slLetters; rw [hws, itemsString_grow_sl _ _ L hL]
  have gV : itemsString rf.1.program V = itemsString ws V := by rw [hws]; exact itemsString_grow_sl _ _ V hV
  have hdet : K.detached t rf.1.program N = K.detached t ws N := by rw [hws]; exact hK t ws more N hB ht
  have hstub : slStubCups rf.1.program t₀ stubs = slStubCups ws t₀ stubs := by
    unfold slStubCups
    simp only
    congr 1
    funext x
    rw [hlet _ fun y hy => hc₀ y (List.mem_of_mem_drop hy)]
  have hcn := slCupsFit_nodes _ _ _ hfit
  have hfit₁ : SlCupsFit rf.1.program (slStubCups rf.1.program t₀ stubs) (K.detached t rf.1.program N).tgt := by
    rw [hstub, hdet, hws]; exact slCupsFit_grow _ _ _ _ hfit
  have hTb₁ : slCupTgt rf.1.program (slStubCups rf.1.program t₀ stubs) (K.detached t rf.1.program N).tgt =
      [] ++ WordNode.dualWord (itemsString rf.1.program V) := by
    rw [hstub, hdet, hws, slCupTgt_grow _ _ _ _ hcn, ← hws, gV]; exact hTb
  have ht₁ : t.NodesBelow rf.1.program.length := RTree.nodesBelow_le (by rw [hws]; simp) t ht
  have hVl : ∀ x ∈ V, x.1 < rf.1.program.length := fun x hx => by
    rw [hws, List.length_append]; have := hV x hx; omega
  have hT' : (rfVal K rf).tgt = itemsString rf.1.program V ++ ([] : Word) := by rw [hT, gV]; simp
  have hC' : ([] : Word).length = slLetters rf.1.program t₀.contour - slLetters rf.1.program V := by
    rw [hlet _ hc₀, hlet V hV, hC]; rfl
  have hgrow : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → itemsString rf.1.program L = itemsString ws L :=
    fun L hL => by rw [hws]; exact itemsString_grow_sl _ _ L hL
  have hc₁ : ∀ x ∈ t₀.clearStubs.contour, x.1 < rf.1.program.length := fun x hx => by
    rw [hws, List.length_append]; have := hc₀' x hx; omega
  obtain ⟨h₁, he₁, ht₁', P, V', B, Rot, -, -, hIS', hBt', hBv', hRt, hRot, hv⟩ := slRetire_spec hK hdim PL ops M hbl
    scale s t t₀ N stubs V 0 none h ht₁ hN (by rw [hdet]; exact hsrc) (by rw [hdet]; exact hnat)
    (by rw [hdet]; exact hgen) hfit₁ hVl hc₁ hT' rfl hC' hTb₁ (by rw [hdet, hgrow _ hc₀']; exact hDet)
    (fun h => by rw [hdet]; exact hU h) (fun C hC => by cases hC)
  refine ⟨h₁, he₁, by rw [ht₁']; rfl, ?_⟩
  rw [hv]
  have hz : ([] ++ ([] : Word)).length = 0 + (slLetters rf.1.program t₀.contour - slLetters rf.1.program V) := by
    rw [hlet _ hc₀, hlet V hV, hC]; rfl
  have hz0 : slLetters rf.1.program t₀.contour - slLetters rf.1.program V = 0 := by
    rw [hlet _ hc₀, hlet V hV, hC]
  rw [slCloseVal_eq K.A.dim P _ V' Rot (Y₂ := ([] : Word)) hz (by rw [hIS', hRt]; simp) [] [] (by rw [hz0]; simp)]
  show sumOver K.A.dim ((Rot.tgt.drop _).take _) _ = _
  have hwin : (Rot.tgt.drop (0 + (slLetters rf.1.program t₀.contour - slLetters rf.1.program V))).take
      (itemsString P V').length = WordNode.dualWord (itemsString ws V) := by
    rw [hIS', ← hz, hRt]; simp [gV, length_dualWord']
  rw [hwin]
  refine sumOver_congr K.A.dim _ fun u hu => ?_
  have lu : u.length = (itemsString ws V).length := by rw [valid_length hu, length_dualWord']
  simp only [List.take_nil, List.drop_nil, List.nil_append, List.append_nil]
  have e := hRot u.reverse u [] (by rw [List.length_reverse, gV]; exact lu) (by simp [lu, gV])
  rw [e, tensor_f_append _ _ _ _ (by rw [hT, List.length_reverse, lu])]
  congr 1
  rw [hBv' u (by rw [hBt', gV]; simpa using hu)]
  rw [show slBoxOfVal K ops scale t rf.1.program N = slBoxOfVal K ops scale t ws N by
    unfold slBoxOfVal slBoxVal; rw [hdet],
    hstub, hws, slCupVal_grow _ _ _ _ _ hcn]

end Chain

end SymPlGH.Paper.Section14Record
