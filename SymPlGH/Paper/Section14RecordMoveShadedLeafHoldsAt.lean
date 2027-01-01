module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafRunInvAt
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherSurvive
public import SymPlGH.Paper.Section14RecordMoveShadedLeafReadouts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafNumbers
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDepths

/-!
# The record after the shaded doubled leaf describes the state after the move, away from the final digon (Lemma
14.9(b), proof of Lemma 14.23)

Away from the final digon, the faces of the record after the shaded doubled leaf are the merged face at the index of
`W` and the other faces carried through the move. When the merged face is matched by the face of the state after the
move that holds `W` (the outer face when `W` is the outer face of the record, the first inner white face otherwise),
the record after the move describes the state after the move (`SlAt.denotes_nonfinal`), and it is a record of the run
at exponent `q - 1` with the numbers of a move (`SlAt.holds_nonfinal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Lists with one entry put in -/

theorem forall₂_insertIdx_sl {α β : Type} {R : α → β → Prop} {a : α} {b : β} (hab : R a b) :
    ∀ (n : ℕ) {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → n ≤ l₁.length →
      List.Forall₂ R (l₁.insertIdx n a) (l₂.insertIdx n b)
  | 0, l₁, l₂, h, _ => by simpa using List.Forall₂.cons hab h
  | n + 1, [], [], .nil, hn => by simp at hn
  | n + 1, x :: l₁, y :: l₂, .cons hxy h, hn => by
    simp only [List.insertIdx_succ_cons]
    exact .cons hxy (forall₂_insertIdx_sl hab n h (by simpa using hn))

theorem mapIdx_eq_map_sl {α β : Type} (g : α → β) :
    ∀ (l : List α) (f : ℕ → α → β), (∀ i a, f i a = g a) → l.mapIdx f = l.map g
  | [], _, _ => rfl
  | a :: l, f, h => by
    rw [List.mapIdx_cons, List.map_cons, h, mapIdx_eq_map_sl g l _ fun i a => h (i + 1) a]

theorem mapIdx_ite_eq_insertIdx_sl {α β : Type} (m : β) (g : α → β) :
    ∀ (l : List α) (j : ℕ), j < l.length →
      l.mapIdx (fun i f => if i = j then m else g f) = ((l.eraseIdx j).map g).insertIdx j m
  | [], j, hj => by simp at hj
  | a :: l, 0, _ => by
    simp only [List.mapIdx_cons, ↓reduceIte, List.eraseIdx_cons_zero, List.insertIdx_zero, List.cons.injEq,
      true_and]
    exact mapIdx_eq_map_sl g l _ fun i f => by simp
  | a :: l, j + 1, hj => by
    simp only [List.mapIdx_cons, List.eraseIdx_cons_succ, List.map_cons, List.insertIdx_succ_cons,
      List.cons.injEq]
    refine ⟨by simp, ?_⟩
    have := mapIdx_ite_eq_insertIdx_sl m g l j (by simpa using hj)
    rw [← this]
    congr 1
    funext i f
    simp

theorem mapIdx_ite_zero_sl {α : Type} (m : α) (g : α → α) (a : α) (l : List α) :
    (a :: l).mapIdx (fun i f => if i = 0 then m else g f) = m :: l.map g := by
  simp only [List.mapIdx_cons, ↓reduceIte, List.cons.injEq, true_and]
  exact mapIdx_eq_map_sl g l _ fun i f => by simp

theorem mapIdx_ite_succ_sl {α : Type} (m : α) (g : α → α) (a : α) (l : List α) (j : ℕ) :
    (a :: l).mapIdx (fun i f => if i = j + 1 then m else g f) =
      g a :: l.mapIdx (fun i f => if i = j then m else g f) := by
  simp only [List.mapIdx_cons, show (0 : ℕ) ≠ j + 1 from (Nat.succ_ne_zero j).symm, ↓reduceIte, List.cons.injEq,
    true_and]
  congr 1
  funext i f
  simp

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The match of the merged face after the shaded doubled leaf** (away from the final digon): for every enumeration
of the darts after the move by their ranks among the kept darts, when `W` is the outer face of the record the merged
face is matched by the outer face of the state after the move, and otherwise by its first inner white face. -/
def MergedMatch (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (scale : ℕ → ℕ) (N : ℕ) (r' : Record)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) : Prop :=
  ∀ e' : k.Dart ≃ Fin r'.graph.count,
    (∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z))) →
    (faceOf r (r.graph.L d) = 0 → ∃ ds₀ : List k.Dart, (k.final Kt).pieces = [.face ds₀] ∧
      FaceMatch K r' (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e' (k.final Kt).frame.dc.entry
        (k.final Kt).ltr (r.slMerged ops scale d N) ds₀ (k.final Kt).outerMap (k.final Kt).frame.outerReading) ∧
    (faceOf r (r.graph.L d) ≠ 0 → ∃ w' rest', (k.final Kt).whites = w' :: rest' ∧
      FaceMatch K r' (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e' (k.final Kt).frame.dc.entry
        (k.final Kt).ltr (r.slMerged ops scale d N) w'.ds w'.R ((k.final Kt).frame.dc.reading w'.ds))

/-- **The record after the shaded doubled leaf describes the state after the move**, away from the final digon, when
its merged face is matched. -/
theorem denotes_nonfinal (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) (h : SlAt Kt K letters decs PM r d nm e st ds c y k)
    {ops : KitFormOps K Kt letters (kbank K) (kgen K)} {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} {r' : Record} (hop : shadedLeafOpAt ops test scale r d = some r')
    (hf : r.graph.slFinal d = false) {N : ℕ} (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hW : MergedMatch ops scale N r' h) :
    Denotes Kt K r' (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (k.final Kt) := by
  have hd0 := h.dart
  subst hd0
  have hdim : K.A.dim = Kt.dim := h.den.1
  have hs := h.stageInv
  have hrun := h.run
  obtain ⟨-, hg, -, hpok, hcase⟩ := shadedLeafOp_some ops test scale hop
  rcases hcase with ⟨hfin, -⟩ | ⟨-, hvt, hst⟩
  · rw [hf] at hfin; cases hfin
  obtain ⟨N', hN', -, -, -, hfa⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
  rw [hN] at hN'; cases hN'
  have hext : r.Extends r' := by
    obtain ⟨⟨more, hm, -⟩, ⟨new, hn, -⟩⟩ := shadedLeafOp_grows ops test scale hop
    obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hrun (e y).val
    exact ⟨⟨m₀ ++ more, by rw [hm, hm₀, List.append_assoc]⟩, ⟨new, hn⟩⟩
  have hiW := (slFaceShape_of_denotes h.den h.uinv hrun h.applies hf).W_lt
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp₀, hmO⟩, -⟩, -⟩ := h.den
  have hds : ds = ds₀ := by
    rw [h.pieces] at hp₀; simp only [List.cons.injEq, Piece.face.injEq, and_true] at hp₀; exact hp₀
  subst hds
  have hd := h.den
  have hv := h.valid
  have hb := h.black
  have hmv := h.move
  have hcd := h.away
  have hsp := h.spot
  have hp := h.pieces
  have hu := h.uinv
  have hcl := h.clean
  have hFsd := h.forms
  have hW' := hW
  have ha := h.applies
  obtain ⟨hU, e', he', ⟨hL', hR', hS', hC', hN''⟩, hV, hFr, hk₁, hk₂⟩ :=
    SLCase.Valid.denotes_parts laws hcp hv hd hu hrun hcl hp hsp hb hmv hcd ha hf hg hvt hst hpok
  obtain ⟨hlet, hlegs, hcorn⟩ :=
    SLCase.Valid.denotes_fields laws hcp hv hd hu hrun hcl hp hsp hb hmv hcd ha hf hg hvt hst hpok
  have hrd := SLCase.Valid.readoutWords laws hcp hv hd hu hrun hcl hp hsp hb hmv hcd ha hf hg hvt hst hpok
  obtain ⟨hWo, hWi⟩ := hW' e' he'
  refine ⟨hdim, ⟨e', hL', hR', hS', hC', hN'', hV, hFr, ?_⟩, hlet, hrd, hlegs, hcorn⟩
  rw [hfa]
  set iW := faceOf r (r.graph.L (e y).val) with hiWdef
  have hfm : ∀ g : ℕ → (List ℕ × List (List RItem) × ℕ) → (List ℕ × List (List RItem) × ℕ),
      r.faces.mapIdx g = (outer :: inner).mapIdx g := fun g => by rw [hfaces]
  rw [hfm]
  have htail : r.faces.tail = inner := by rw [hfaces]; rfl
  by_cases h0 : iW = 0
  · -- `W` is the outer face of the record
    obtain ⟨ds₁, hp₁, hm₁⟩ := hWo h0
    obtain ⟨ws₀, hperm, hF⟩ := SLCase.Valid.other_faces_match_op laws hcp hK hv hd hu hrun hs hcl hp hsp hb hmv hcd ha hf
      hFsd ops test scale hop hext e' he'
    simp only [← hiWdef, h0, if_true, htail] at hperm hF
    refine ⟨r.slMerged ops scale (e y).val N, inner.map (r.slFi (e y).val), ?_, .inl ⟨ds₁, hp₁, hm₁⟩, ws₀, hperm, hF⟩
    rw [h0]
    exact mapIdx_ite_zero_sl _ _ outer inner
  · -- `W` is an inner face of the record
    obtain ⟨w', rest', hwh, hm'⟩ := hWi h0
    have h0' : 0 < r.faces.length := by rw [hfaces]; simp
    have hW0 : 0 ≠ faceOf r (r.graph.L (e y).val) := fun e₀ => h0 e₀.symm
    have hr0 : r.faces[0] = outer := by simp [hfaces]
    have hmO' : FaceMatch K r nm e st.frame.dc.entry st.ltr (r.faces[0]) ds st.outerMap st.frame.outerReading := by
      rw [hr0]; exact hmO
    obtain ⟨hpF, hmF⟩ := SLCase.Valid.other_outer_match_op laws hcp hK hv hd hu hrun hs hcl hp hsp hb hmv hcd ha hf
      hFsd ops test scale hop hext e' he' h0' hW0 hmO'
    obtain ⟨ws₀, hperm, hF⟩ := SLCase.Valid.other_faces_match_op laws hcp hK hv hd hu hrun hs hcl hp hsp hb hmv hcd ha hf
      hFsd ops test scale hop hext e' he'
    simp only [← hiWdef, h0, if_false, htail, hwh, List.tail_cons] at hperm hF
    rw [hr0] at hmF
    obtain ⟨j, hj⟩ : ∃ j, iW = j + 1 := ⟨iW - 1, by omega⟩
    have hjl : j < inner.length := by
      have := hiW; rw [hfaces, hj] at this; simpa using this
    rw [hj, Nat.add_sub_cancel] at hF
    refine ⟨r.slFi (e y).val outer, ((inner.eraseIdx j).map (r.slFi (e y).val)).insertIdx j
      (r.slMerged ops scale (e y).val N), ?_, .inl ⟨_, hpF, hmF⟩, ws₀.insertIdx j w', ?_, ?_⟩
    · rw [hj, mapIdx_ite_succ_sl, mapIdx_ite_eq_insertIdx_sl _ _ _ _ hjl]
    · have hlen : j ≤ ws₀.length := by
        have := hF.length_eq; simp only [List.length_map, List.length_eraseIdx_of_lt hjl] at this; omega
      rw [hwh]
      exact (List.perm_insertIdx w' ws₀ hlen).trans (List.Perm.cons w' hperm)
    · refine forall₂_insertIdx_sl ?_ j hF ?_
      · exact hm'
      · simp only [List.length_map, List.length_eraseIdx_of_lt hjl]; omega

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (Dd : FramedProductData P Rp)

/-- **The shaded doubled leaf away from the final digon keeps a record of the run**, at exponent `q - 1`, with four
darts fewer, the growth of a move, no more readout leaves, and corner leaves and vertices half its darts, when the
merged face is matched. -/
theorem holds_nonfinal (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hBF : DetachedBoxForm K Kt letters decs test scale) {x : Input Dd}
    (hH : Holds Dd K Kt letters decs PM x r) (h : SlAt Kt K letters decs PM r d nm e st ds c y k)
    (hval : value Dd x = (n : ℂ) ^ r.q * uvalue Kt st) {r' : Record}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hW : MergedMatch ops scale N r' h) :
    Holds Dd K Kt letters decs PM x r' ∧ r'.q + 1 = r.q ∧ r'.graph.count + 4 = r.graph.count ∧
      r'.programNodes ≤ r.programNodes + 83 * gsize Dd x + 32 ∧
      r'.exprNodes ≤ r.exprNodes + 7 * (36 * gsize Dd x + 20) ∧
      r'.treeReadouts ≤ r.treeReadouts + 1 ∧ 2 * (r'.treeCorners + r'.vertexTrees.length) = r'.graph.count := by
  obtain ⟨-, hD, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, -⟩ := hH
  obtain ⟨hR, hFS, hon⟩ := h.runInv_nonfinal laws hcp hK PL ops hrot M hbl hBF hop hf hN
  have hden := h.denotes_nonfinal laws hcp hK hop hf hN hW
  obtain ⟨hq, hc4, hp, hx, hro, hle, hco⟩ := shadedLeafOp_numbers ops test scale h.den h.uinv h.run h.applies hop
    hcnt4 hcr hcnt hrd (v := vertices Dd x) (fun hf' => by rw [hf] at hf'; cases hf')
  obtain ⟨-, -, hU', -, hvalF⟩ := h.final_inl laws hcp hf
  have hcl' : (k.final Kt).Clean := clean_clean₃ Kt _
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨⟨hR, shadedLeafOp_readoutDepths ops test scale h.run hD hop, le_trans hle hleaves, by omega, by omega, hkq, hn, hco, by omega,
    slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy, k.Dart, inferInstance, inferInstance, k.final Kt, hden, hU',
    hcl', hon, hFS, ?_⟩, hq, hc4, by unfold gsize; omega, by unfold gsize; omega, by omega, hco⟩
  rw [hval]
  unfold uvalue
  rw [hvalF 0 0, hkq, ← hq, pow_succ]
  field_simp

end SlAt

end SymPlGH.Paper.Section14Record
