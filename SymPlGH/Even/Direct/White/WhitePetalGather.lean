module

public import SymPlGH.Even.Direct.White.WhitePetalGatherParts
public import SymPlGH.Even.Direct.White.WhitePetalShapeFold
public import SymPlGH.Even.Direct.White.WhitePetalInteriorNatural
public import SymPlGH.Even.Direct.White.WhiteBigonChordPrepared

/-!
# The gather of the vacua of the petal

Lemma 14.11. The interior of the petal is a
plane disk of old nodes on the outer ribbon `u` of the loop (`ReplayTable.PetalFuseHyps`). The fusion writer replaces
it by one owner `J(ω_B ⊗ ω_A)`. When the factor of the owner on the bank of the shore of the hub is a vacuum `ω`, the
ungluing writer puts `ω` on a born wire `r`, and the drawing is a gather of the bundled drawing whose unit is the scale
of the fusion (`ReplayTable.FoldedExtraction.petalGather_fold`). When that factor is empty, the interior is transparent
for the strand of the shore (`ReplayTable.FoldedExtraction.petalGather_clear`). An owner on `u` with a vacuum unglued
onto `r` through the genuine current cup is natural (`ReplayTable.unglueLast_natural`,
`ReplayTable.unglueFirst_natural`) and is the interior of the petal in the form `ψ' = L ω_N`
(`ReplayTable.unglueWriteLast_interior`, `ReplayTable.unglueWriteFirst_interior`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner

/-- The factor of a payload on the vacua of a bank: `fb` on the bank `true`, `fa` on the bank `false`. -/
def NFPay.bankFactor {K : Type} (pay : NFPay K) : Bool → Option ℕ
  | true => pay.fb
  | false => pay.fa

/-- A node reading two ribbons in the other order is a disk on them. -/
theorem diskOn_single_swap (v : MacroVertex) (x y : ℕ) (hv : v.2.map Prod.fst = [y,x]) : DiskOn [v] [x,y] := by
  intro labO hO _
  obtain ⟨row,rfl⟩ : ∃ row, labO = [row] := by
    match labO, hO with
    | [row], _ => exact ⟨row,rfl⟩
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h
  have hrow : row.map Prod.fst = [y,x] := by simpa [hv] using hO
  obtain ⟨p,q,rfl⟩ : ∃ p q, row = [p,q] := by
    match row, hrow with
    | [p,q], _ => exact ⟨p,q,rfl⟩
    | [], h => simp at h
    | [_], h => simp at h
    | _ :: _ :: _ :: _, h => simp at h
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hrow
  refine ⟨[q,p],by simp [hrow.1,hrow.2],fun z hz => by simp at hz ⊢; tauto,
    LabelSteps.rotate [p,q] [q,p] [] [[q,p]] ⟨1,rfl⟩ (.refl _)⟩

/-- The hub region, the rest, the gathered owner and its vacuum, reordered as the region of the fold. -/
theorem petalHub_fold_perm {α : Type} (c k st ow vac : α) (Z : List α) :
    ([c,k,st] ++ Z ++ [ow,vac]).Perm ([c,vac,k] ++ (st :: [ow]) ++ Z) := by
  have h1 : (Z ++ [ow,vac]).Perm (ow :: vac :: Z) := List.perm_append_comm
  have h2 : ([k,st,ow] ++ vac :: Z).Perm (vac :: ([k,st,ow] ++ Z)) := List.perm_middle
  simp only [List.cons_append,List.nil_append] at h2 ⊢
  exact List.Perm.cons c (((h1.cons st).cons k).trans h2)

/-- The hub region, the interior and the rest, reordered as the region of the transparent loop. -/
theorem petalHub_clear_perm {α : Type} (c k st : α) (O Z : List α) :
    ([c,k,st] ++ O ++ Z).Perm ([c] ++ (st :: O) ++ (k :: Z)) := by
  simp only [List.cons_append,List.nil_append]
  exact List.Perm.cons c (List.perm_middle (l₁ := st :: O)).symm

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- A natural factor stays natural over a longer program. -/
theorem FactorNatural.append {ws : WordProgram} {s : Bool} {e : Expr} (h : T.FactorNatural ws s e)
    (inside : e.Within ws.length) (more : WordProgram) : T.FactorNatural (ws ++ more) s e := by
  rcases h with ⟨w,rfl,hw⟩ | ⟨w,rfl,old⟩ | ⟨l,hl,x,y,rfl,hx,old⟩
  · exact Or.inl ⟨w,rfl,by rw [WordProgram.word_append _ _ inside]; exact hw⟩
  · exact Or.inr (Or.inl ⟨w,rfl,by rw [WordProgram.word_append _ _ inside]; exact old⟩)
  · exact Or.inr (Or.inr ⟨l,hl,x,y,rfl,by rw [WordProgram.word_append _ _ inside.1]; exact hx,
      by rw [WordProgram.word_append _ _ inside.2]; exact old⟩)

/-- **The owner with its last factor unglued is natural** for the passage of the strand of a shore (Section 14):
its first factor is natural, its cup reads old letters and its map is natural. -/
theorem unglueLast_natural (m : Macro) (wf : m.WellFormed) {v : MacroVertex} {Z : List MacroVertex}
    (hn : m.2.2.Perm (v :: Z)) {vb J : Expr} {κ ω x y r : ℕ} (s : Bool)
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (hx : m.1.word x = []) (hb : vb.src m.1 = [])
    (hsrc : J.src m.1 = vb.tgt m.1 ++ m.1.word y) (htgt : J.tgt m.1 = v.2.flatMap (portWord (macroWord m)))
    (fresh : r ∉ m.2.1.map Prod.fst) (typedJ : J.Typed m.1) (hvb : T.FactorNatural m.1 s vb)
    (natJ : IsNaturalMap T.alphabet.dim T.q (T.pass s) (J.src m.1) (J.tgt m.1) (J.eval T.alphabet m.1))
    (oldY : ∀ a ∈ m.1.word y, a.1 ∈ T.oldLetters)
    (hκ : ∀ u t, Valid T.alphabet.dim (WordNode.dualWord (m.1.word y)) u → Valid T.alphabet.dim (m.1.word y) t →
      T.alphabet.coupon κ [] (WordNode.dualWord (m.1.word y) ++ m.1.word y) (u ++ t) [] =
        if t = u.reverse then 1 else 0)
    (hone : (m.1.word y).length = 1) :
    IsNaturalState T.alphabet.dim T.q (T.pass s)
      ((v.2 ++ [(r,true)]).flatMap (portWord (macroWord (unglueWriteLast m v vb J κ ω x y r))))
      (nodeState T.alphabet (unglueWriteLast m v vb J κ ω x y r).1 (macroWord (unglueWriteLast m v vb J κ ω x y r))
        (.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length), v.2 ++ [(r,true)])) := by
  obtain ⟨-, -, -, -, wr, -, words'⟩ := unglueWriteLast_spec T.alphabet m wf hn hv hx hb hsrc htgt fresh hκ hone
  have vIn : v ∈ m.2.2 := hn.symm.subset List.mem_cons_self
  obtain ⟨⟨ib, ⟨ix, iy⟩⟩, iJ⟩ := wf.recipes v vIn _ hv
  obtain ⟨-, oldW, wz, -, -⟩ := unglueWords_spec m iy
  have hcup := cupCoupon_unglue T.alphabet m iy ix hx hκ
  have wy : (m.1 ++ unglueWords m y).word y = m.1.word y := oldW y iy
  have wb := Expr.words_append m.1 (unglueWords m y) vb ib
  have wJ := Expr.words_append m.1 (unglueWords m y) J iJ
  have portName : ∀ q ∈ v.2, q.1 ∈ m.2.1.map Prod.fst := fun q hq => wf.ports v vIn q hq
  have e1 : (v.2 ++ [(r,true)]).flatMap (portWord (macroWord (unglueWriteLast m v vb J κ ω x y r))) =
      (Expr.tensor J (cupSnake κ x (m.1.length + 1) m.1.length)).tgt (m.1 ++ unglueWords m y) := by
    show _ = J.tgt (m.1 ++ unglueWords m y) ++ (cupSnake κ x (m.1.length + 1) m.1.length).tgt (m.1 ++ unglueWords m y)
    rw [cupSnake_tgt, wJ.2, htgt, wz, List.flatMap_append]
    congr 1
    · exact List.flatMap_congr fun q hq => by simp only [portWord, words' q.1 (portName q hq)]
    · simp [portWord, wr]
  have hcupN : T.FactorNatural (m.1 ++ unglueWords m y) s (.cup y) :=
    Or.inr (Or.inl ⟨y, rfl, fun a ha => oldY a (by rwa [wy] at ha)⟩)
  have src' : (Expr.tensor J (cupSnake κ x (m.1.length + 1) m.1.length)).src (m.1 ++ unglueWords m y) =
      vb.tgt (m.1 ++ unglueWords m y) ++ (Expr.cup y).tgt (m.1 ++ unglueWords m y) := by
    show J.src (m.1 ++ unglueWords m y) ++ (cupSnake κ x (m.1.length + 1) m.1.length).src (m.1 ++ unglueWords m y) =
      vb.tgt (m.1 ++ unglueWords m y) ++ ((m.1 ++ unglueWords m y).word y ++
        WordNode.dualWord ((m.1 ++ unglueWords m y).word y))
    rw [cupSnake_src _ hcup.1, wJ.1, wb.2, hsrc, wz, wy, List.append_assoc]
  have natJ' : IsNaturalMap T.alphabet.dim T.q (T.pass s) (J.src (m.1 ++ unglueWords m y))
      (J.tgt (m.1 ++ unglueWords m y)) (J.eval T.alphabet (m.1 ++ unglueWords m y)) := by
    rw [wJ.1, wJ.2, Expr.eval_append T.alphabet m.1 (unglueWords m y) J iJ]
    exact natJ
  have nat' : IsNaturalMap T.alphabet.dim T.q (T.pass s)
      ((Expr.tensor J (cupSnake κ x (m.1.length + 1) m.1.length)).src (m.1 ++ unglueWords m y))
      ((Expr.tensor J (cupSnake κ x (m.1.length + 1) m.1.length)).tgt (m.1 ++ unglueWords m y))
      ((Expr.tensor J (cupSnake κ x (m.1.length + 1) m.1.length)).eval T.alphabet (m.1 ++ unglueWords m y)) := by
    have e : (Expr.tensor J (cupSnake κ x (m.1.length + 1) m.1.length)).eval T.alphabet (m.1 ++ unglueWords m y) =
        fun o i => J.eval T.alphabet (m.1 ++ unglueWords m y) (o.take (J.tgt (m.1 ++ unglueWords m y)).length)
            (i.take (J.src (m.1 ++ unglueWords m y)).length) *
          (cupSnake κ x (m.1.length + 1) m.1.length).eval T.alphabet (m.1 ++ unglueWords m y)
            (o.drop (J.tgt (m.1 ++ unglueWords m y)).length) (i.drop (J.src (m.1 ++ unglueWords m y)).length) := by
      funext o i
      rw [Expr.eval_tensor_def]
    rw [e]
    exact isNaturalMap_tensor natJ' (natural_cupSnake hcup s)
  show IsNaturalState T.alphabet.dim T.q (T.pass s) _ (fun y' => (Expr.comp (.tensor vb (.cup y))
    (.tensor J (cupSnake κ x (m.1.length + 1) m.1.length))).eval T.alphabet (m.1 ++ unglueWords m y) y' [])
  rw [e1]
  exact ownerState_natural (hvb.append ib _) hcupN
    ⟨typed_append m.1 (unglueWords m y) J iJ typedJ, cupSnake_typed _ hcup.2.1⟩ src' nat'

/-- **The owner with its first factor unglued is natural** for the passage of the strand of a shore (Section 14):
as `unglueLast_natural`, the leg read first. -/
theorem unglueFirst_natural (m : Macro) (wf : m.WellFormed) {v : MacroVertex} {Z : List MacroVertex}
    (hn : m.2.2.Perm (v :: Z)) {va J : Expr} {κ ω x y r : ℕ} (s : Bool)
    (hv : v.1 = .inr (.comp (.tensor (.coupon ω x y) va) J)) (hx : m.1.word x = [])
    (hsrc : J.src m.1 = m.1.word y ++ va.tgt m.1) (htgt : J.tgt m.1 = v.2.flatMap (portWord (macroWord m)))
    (fresh : r ∉ m.2.1.map Prod.fst) (typedJ : J.Typed m.1) (hva : T.FactorNatural m.1 s va)
    (natJ : IsNaturalMap T.alphabet.dim T.q (T.pass s) (J.src m.1) (J.tgt m.1) (J.eval T.alphabet m.1))
    (oldY : ∀ a ∈ m.1.word y, a.1 ∈ T.oldLetters)
    (hκ : ∀ u t, Valid T.alphabet.dim (WordNode.dualWord (m.1.word y)) u → Valid T.alphabet.dim (m.1.word y) t →
      T.alphabet.coupon κ [] (WordNode.dualWord (m.1.word y) ++ m.1.word y) (u ++ t) [] =
        if t = u.reverse then 1 else 0)
    (hone : (m.1.word y).length = 1) :
    IsNaturalState T.alphabet.dim T.q (T.pass s)
      (((r,true) :: v.2).flatMap (portWord (macroWord (unglueWriteFirst m v va J κ ω x y r))))
      (nodeState T.alphabet (unglueWriteFirst m v va J κ ω x y r).1 (macroWord (unglueWriteFirst m v va J κ ω x y r))
        (.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length), (r,true) :: v.2)) := by
  obtain ⟨-, -, -, -, wr, -, words'⟩ := unglueWriteFirst_spec T.alphabet m wf hn hv hx hsrc fresh hκ hone
  have vIn : v ∈ m.2.2 := hn.symm.subset List.mem_cons_self
  obtain ⟨⟨⟨ix, iy⟩, ia⟩, iJ⟩ := wf.recipes v vIn _ hv
  obtain ⟨-, oldW, wz, -, -⟩ := unglueWords_spec m iy
  have hcup := cupCoupon_unglue T.alphabet m iy ix hx hκ
  have wy : (m.1 ++ unglueWords m y).word y = m.1.word y := oldW y iy
  have wa := Expr.words_append m.1 (unglueWords m y) va ia
  have wJ := Expr.words_append m.1 (unglueWords m y) J iJ
  have portName : ∀ q ∈ v.2, q.1 ∈ m.2.1.map Prod.fst := fun q hq => wf.ports v vIn q hq
  have e1 : ((r,true) :: v.2).flatMap (portWord (macroWord (unglueWriteFirst m v va J κ ω x y r))) =
      (Expr.tensor (cupSnake κ x (m.1.length + 1) m.1.length) J).tgt (m.1 ++ unglueWords m y) := by
    show _ = (cupSnake κ x (m.1.length + 1) m.1.length).tgt (m.1 ++ unglueWords m y) ++ J.tgt (m.1 ++ unglueWords m y)
    rw [cupSnake_tgt, wJ.2, htgt, wz, List.flatMap_cons]
    congr 1
    · simp [portWord, wr]
    · exact List.flatMap_congr fun q hq => by simp only [portWord, words' q.1 (portName q hq)]
  have hcupN : T.FactorNatural (m.1 ++ unglueWords m y) s (.cup m.1.length) := by
    refine Or.inr (Or.inl ⟨m.1.length, rfl, fun a ha => ?_⟩)
    rw [wz] at ha
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨⟨c, f⟩, hc, rfl⟩ := ha
    exact oldY (c, f) hc
  have src' : (Expr.tensor (cupSnake κ x (m.1.length + 1) m.1.length) J).src (m.1 ++ unglueWords m y) =
      (Expr.cup m.1.length).tgt (m.1 ++ unglueWords m y) ++ va.tgt (m.1 ++ unglueWords m y) := by
    show (cupSnake κ x (m.1.length + 1) m.1.length).src (m.1 ++ unglueWords m y) ++ J.src (m.1 ++ unglueWords m y) =
      ((m.1 ++ unglueWords m y).word m.1.length ++
        WordNode.dualWord ((m.1 ++ unglueWords m y).word m.1.length)) ++ va.tgt (m.1 ++ unglueWords m y)
    rw [cupSnake_src _ hcup.1, wJ.1, wa.2, hsrc, wz, dualWord_dualWord, List.append_assoc]
  have natJ' : IsNaturalMap T.alphabet.dim T.q (T.pass s) (J.src (m.1 ++ unglueWords m y))
      (J.tgt (m.1 ++ unglueWords m y)) (J.eval T.alphabet (m.1 ++ unglueWords m y)) := by
    rw [wJ.1, wJ.2, Expr.eval_append T.alphabet m.1 (unglueWords m y) J iJ]
    exact natJ
  have nat' : IsNaturalMap T.alphabet.dim T.q (T.pass s)
      ((Expr.tensor (cupSnake κ x (m.1.length + 1) m.1.length) J).src (m.1 ++ unglueWords m y))
      ((Expr.tensor (cupSnake κ x (m.1.length + 1) m.1.length) J).tgt (m.1 ++ unglueWords m y))
      ((Expr.tensor (cupSnake κ x (m.1.length + 1) m.1.length) J).eval T.alphabet (m.1 ++ unglueWords m y)) := by
    have e : (Expr.tensor (cupSnake κ x (m.1.length + 1) m.1.length) J).eval T.alphabet (m.1 ++ unglueWords m y) =
        fun o i => (cupSnake κ x (m.1.length + 1) m.1.length).eval T.alphabet (m.1 ++ unglueWords m y)
            (o.take ((cupSnake κ x (m.1.length + 1) m.1.length).tgt (m.1 ++ unglueWords m y)).length)
            (i.take ((cupSnake κ x (m.1.length + 1) m.1.length).src (m.1 ++ unglueWords m y)).length) *
          J.eval T.alphabet (m.1 ++ unglueWords m y)
            (o.drop ((cupSnake κ x (m.1.length + 1) m.1.length).tgt (m.1 ++ unglueWords m y)).length)
            (i.drop ((cupSnake κ x (m.1.length + 1) m.1.length).src (m.1 ++ unglueWords m y)).length) := by
      funext o i
      rw [Expr.eval_tensor_def]
    rw [e]
    exact isNaturalMap_tensor (natural_cupSnake hcup s) natJ'
  show IsNaturalState T.alphabet.dim T.q (T.pass s) _ (fun y' => (Expr.comp (.tensor (.cup m.1.length) va)
    (.tensor (cupSnake κ x (m.1.length + 1) m.1.length) J)).eval T.alphabet (m.1 ++ unglueWords m y) y' [])
  rw [e1]
  exact ownerState_natural hcupN (hva.append ia _)
    ⟨cupSnake_typed _ hcup.2.1, typed_append m.1 (unglueWords m y) J iJ typedJ⟩ src' nat'

/-- **The owner with its last factor unglued is the interior of the petal** (Section 14): an owner on the one
ribbon `u` whose first factor and map are natural for the strand of the shore and whose last factor is a vacuum coupon
on an old word, unglued onto the born wire `r` through a genuine current cup, is a disk on `u`, `r`, natural in the form
`ψ' = L ω_N`. -/
theorem unglueWriteLast_interior [CharZero K] (m : Macro) (wf : m.WellFormed) {v : MacroVertex}
    {Z : List MacroVertex} (hn : m.2.2.Perm (v :: Z)) {vb J : Expr} {κ ω x y r u : ℕ} (s : Bool)
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (hu : v.2 = [(u,false)]) (hx : m.1.word x = [])
    (hb : vb.src m.1 = []) (hsrc : J.src m.1 = vb.tgt m.1 ++ m.1.word y)
    (htgt : J.tgt m.1 = v.2.flatMap (portWord (macroWord m))) (fresh : r ∉ m.2.1.map Prod.fst)
    (typedJ : J.Typed m.1) (hvb : T.FactorNatural m.1 s vb)
    (natJ : IsNaturalMap T.alphabet.dim T.q (T.pass s) (J.src m.1) (J.tgt m.1) (J.eval T.alphabet m.1))
    (oldU : ∀ a ∈ macroWord m u, a.1 ∈ T.oldLetters) (oldY : ∀ a ∈ m.1.word y, a.1 ∈ T.oldLetters)
    (hκ : ∀ u' t, Valid T.alphabet.dim (WordNode.dualWord (m.1.word y)) u' → Valid T.alphabet.dim (m.1.word y) t →
      T.alphabet.coupon κ [] (WordNode.dualWord (m.1.word y) ++ m.1.word y) (u' ++ t) [] =
        if t = u'.reverse then 1 else 0)
    (hone : (m.1.word y).length = 1) :
    T.PetalInterior (unglueWriteLast m v vb J κ ω x y r) s (m.1.word y) (macroWord m u) u r []
      [(.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length),[(u,false),(r,true)])] := by
  obtain ⟨-,wf',nodes',-,wr,-,words'⟩ := unglueWriteLast_spec T.alphabet m wf hn hv hx hb hsrc htgt fresh hκ hone
  have vIn : v ∈ m.2.2 := hn.symm.subset List.mem_cons_self
  have uName : u ∈ m.2.1.map Prod.fst := wf.ports v vIn (u,false) (by rw [hu]; exact List.mem_singleton_self _)
  have wu : macroWord (unglueWriteLast m v vb J κ ω x y r) u = macroWord m u := words' u uName
  have ur : u ≠ r := fun h => fresh (h ▸ uName)
  refine T.petalInterior_of_disk _ wf' s (m.1.word y) (macroWord m u) u r [] _ ?_ wu wr (by simp [ur]) (by simp)
    (diskOn_single _ u r rfl) ?_ ?_
  · rw [hu] at nodes'
    exact (List.singleton_sublist.mpr (List.mem_append_right _ List.mem_cons_self)).subperm.trans nodes'.symm.subperm
  · intro w hw
    rw [List.mem_singleton] at hw
    subst hw
    have nat := unglueLast_natural m wf hn s hv hx hb hsrc htgt fresh typedJ hvb natJ oldY hκ hone
    rw [hu] at nat
    exact nat
  · intro w hw p hp a ha
    rw [List.mem_singleton] at hw
    subst hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · rw [wu] at ha; exact oldU a ha
    · rw [wr] at ha; exact oldY a ha

/-- **The owner with its first factor unglued is the interior of the petal** (Section 14): as
`unglueWriteLast_interior`, the born wire `r` read first. -/
theorem unglueWriteFirst_interior [CharZero K] (m : Macro) (wf : m.WellFormed) {v : MacroVertex}
    {Z : List MacroVertex} (hn : m.2.2.Perm (v :: Z)) {va J : Expr} {κ ω x y r u : ℕ} (s : Bool)
    (hv : v.1 = .inr (.comp (.tensor (.coupon ω x y) va) J)) (hu : v.2 = [(u,false)]) (hx : m.1.word x = [])
    (hsrc : J.src m.1 = m.1.word y ++ va.tgt m.1)
    (htgt : J.tgt m.1 = v.2.flatMap (portWord (macroWord m))) (fresh : r ∉ m.2.1.map Prod.fst)
    (typedJ : J.Typed m.1) (hva : T.FactorNatural m.1 s va)
    (natJ : IsNaturalMap T.alphabet.dim T.q (T.pass s) (J.src m.1) (J.tgt m.1) (J.eval T.alphabet m.1))
    (oldU : ∀ a ∈ macroWord m u, a.1 ∈ T.oldLetters) (oldY : ∀ a ∈ m.1.word y, a.1 ∈ T.oldLetters)
    (hκ : ∀ u' t, Valid T.alphabet.dim (WordNode.dualWord (m.1.word y)) u' → Valid T.alphabet.dim (m.1.word y) t →
      T.alphabet.coupon κ [] (WordNode.dualWord (m.1.word y) ++ m.1.word y) (u' ++ t) [] =
        if t = u'.reverse then 1 else 0)
    (hone : (m.1.word y).length = 1) :
    T.PetalInterior (unglueWriteFirst m v va J κ ω x y r) s (m.1.word y) (macroWord m u) u r []
      [(.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length),[(r,true),(u,false)])] := by
  obtain ⟨-,wf',nodes',-,wr,-,words'⟩ := unglueWriteFirst_spec T.alphabet m wf hn hv hx hsrc fresh hκ hone
  have vIn : v ∈ m.2.2 := hn.symm.subset List.mem_cons_self
  have uName : u ∈ m.2.1.map Prod.fst := wf.ports v vIn (u,false) (by rw [hu]; exact List.mem_singleton_self _)
  have wu : macroWord (unglueWriteFirst m v va J κ ω x y r) u = macroWord m u := words' u uName
  have ur : u ≠ r := fun h => fresh (h ▸ uName)
  refine T.petalInterior_of_disk _ wf' s (m.1.word y) (macroWord m u) u r [] _ ?_ wu wr (by simp [ur]) ?_
    (diskOn_single_swap _ u r rfl) ?_ ?_
  · rw [hu] at nodes'
    exact (List.singleton_sublist.mpr (List.mem_append_right _ List.mem_cons_self)).subperm.trans nodes'.symm.subperm
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_nil,List.nil_append]
    exact List.Perm.swap _ _ _
  · intro w hw
    rw [List.mem_singleton] at hw
    subst hw
    have nat := unglueFirst_natural m wf hn s hv hx hsrc htgt fresh typedJ hva natJ oldY hκ hone
    rw [hu] at nat
    exact nat
  · intro w hw p hp a ha
    rw [List.mem_singleton] at hw
    subst hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · rw [wr] at ha; exact oldY a ha
    · rw [wu] at ha; exact oldU a ha

variable (T) in
/-- The hub COPY node, the corner of `P_j` and the loop strip of the bundled drawing (Lemma 14.11). -/
def petalHub (s : Bool) (ℓ₁ ℓ₂ la u vo a b : ℕ) (X₁ : List ℕ) : List MacroVertex :=
  [copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ [la])),cornerNode (T.L.corner s) ℓ₂ a b,stripNode (T.strip s) la vo u ℓ₁]

variable (T) in
/-- **The interior of the petal before the gather** (for Lemma 14.13): the bundled drawing reads the hub COPY
node, the corner of `P_j`, the loop strip, the interior `Oold` and the rest `Z`. The interior is a disk on the outer
ribbon `u` of the loop, its ports the two ends of its internal ribbons `IO` and `u`; its nodes are nodes the fusion
takes, typed, their coupons old; its ribbons carry old words based at the source one. The born wire
`sweepName base 6 0` is not a ribbon of the drawing; the ribbons of the hub region are distinct and the other legs of
the COPY node are not the loop. -/
structure PetalFuseHyps (R : RouteTyping) (X : T.FoldedExtraction) (mL : Macro) (s : Bool) (ℓ₁ ℓ₂ la u vo a b : ℕ)
    (X₁ IO : List ℕ) (Oold Z : List MacroVertex) (base : ℕ) : Prop where
  wf : mL.WellFormed
  before : mL.2.2.Perm (T.petalHub s ℓ₁ ℓ₂ la u vo a b X₁ ++ Oold ++ Z)
  kinds : ∀ v ∈ Oold, X.FuseNode mL.1 (macroWord mL) v
  ports : (Oold.flatMap Prod.snd).Perm (bothEnds IO ++ [(u,false)])
  nodup : IO.Nodup
  oldBased : ∀ e ∈ IO ++ [u], (∀ a ∈ macroWord mL e, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord mL e)
  disk : DiskOn Oold [u]
  typed : ∀ v ∈ Oold, NodeTypedAt T R mL v
  oldNodes : ∀ v ∈ Oold, ∀ l, v.1 = .inl l → l ∈ T.oldLabels
  fresh : sweepName base 6 0 ∉ mL.2.1.map Prod.fst
  distinct : [ℓ₁,la,u,vo,ℓ₂,a,b].Nodup
  apart : ∀ e ∈ X₁, e ∉ [ℓ₁,la,u]

namespace PetalFuseHyps

variable {R : RouteTyping} {X : T.FoldedExtraction} {mL : Macro} {s : Bool} {ℓ₁ ℓ₂ la u vo a b : ℕ}
  {X₁ IO : List ℕ} {Oold Z : List MacroVertex} {base : ℕ}

/-- The bundled drawing reads the interior, then the hub and the rest. -/
theorem hn (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    mL.2.2.Perm (Oold ++ (T.petalHub s ℓ₁ ℓ₂ la u vo a b X₁ ++ Z)) :=
  H.before.trans ((List.perm_append_comm.append_right Z).trans (List.Perm.of_eq (List.append_assoc _ _ _)))

/-- The internal ribbons and the outer ribbon are names of the drawing. -/
theorem in_names (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    ∀ e ∈ IO ++ [u], e ∈ mL.2.1.map Prod.fst := by
  intro e he
  obtain ⟨bb,hq⟩ : ∃ bb, (e,bb) ∈ Oold.flatMap Prod.snd := by
    rcases List.mem_append.mp he with h | h
    · exact ⟨false,H.ports.symm.subset (List.mem_append_left _ (mem_bothEnds (p := (e,false)) |>.mpr h))⟩
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨false,H.ports.symm.subset (List.mem_append_right _ (List.mem_singleton_self _))⟩
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hq
  exact H.wf.ports v (H.hn.symm.subset (List.mem_append_left _ hv)) (e,bb) hp

/-- **An internal ribbon of the interior is read inside it only**: it is not `u` and no node outside reads it. -/
theorem internal_away (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) {e : ℕ} (he : e ∈ IO) :
    e ≠ u ∧ ∀ v ∈ T.petalHub s ℓ₁ ℓ₂ la u vo a b X₁ ++ Z, ∀ p ∈ v.2, p.1 ≠ e := by
  have eName : e ∈ mL.2.1.map Prod.fst := H.in_names e (List.mem_append_left _ he)
  have two := H.wf.twice e eName
  rw [(H.hn.flatMap_right (fun v : MacroVertex => v.2.map Prod.fst)).count_eq,List.flatMap_append,
    List.count_append] at two
  have hO : (Oold.flatMap fun v : MacroVertex => v.2.map Prod.fst).count e = (IO ++ (IO ++ [u])).count e :=
    (portList_of_ports H.ports).count_eq e
  rw [hO,List.count_append,List.count_append,List.count_eq_one_of_mem H.nodup he] at two
  have h1 : [u].count e = 0 := by omega
  refine ⟨fun h => by subst h; simp at h1,fun v hv p hp hpe => ?_⟩
  have hm : e ∈ (T.petalHub s ℓ₁ ℓ₂ la u vo a b X₁ ++ Z).flatMap fun v : MacroVertex => v.2.map Prod.fst :=
    List.mem_flatMap.mpr ⟨v,hv,hpe ▸ List.mem_map_of_mem hp⟩
  have := List.count_pos_iff.mpr hm
  omega

/-- The ribbons the hub region reads are names of the drawing, none of them internal to the interior. -/
theorem outer_name (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) {v : MacroVertex}
    (hv : v ∈ T.petalHub s ℓ₁ ℓ₂ la u vo a b X₁) {p : ℕ × Bool} (hp : p ∈ v.2) :
    p.1 ∈ mL.2.1.map Prod.fst ∧ p.1 ∉ IO :=
  ⟨H.wf.ports v (H.before.symm.subset (List.mem_append_left _ (List.mem_append_left _ hv))) p hp,
    fun hI => (H.internal_away hI).2 v (List.mem_append_left _ hv) p hp rfl⟩

/-- The ribbons of the hub region are names of the drawing, none of them internal to the interior. -/
theorem hub_names (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    ∀ e ∈ ℓ₁ :: ℓ₂ :: la :: u :: vo :: a :: b :: X₁, e ∈ mL.2.1.map Prod.fst ∧ e ∉ IO := by
  intro e he
  have hc : copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ [la])) ∈ T.petalHub s ℓ₁ ℓ₂ la u vo a b X₁ := by simp [petalHub]
  have hk : cornerNode (T.L.corner s) ℓ₂ a b ∈ T.petalHub s ℓ₁ ℓ₂ la u vo a b X₁ := by simp [petalHub]
  have hs : stripNode (T.strip s) la vo u ℓ₁ ∈ T.petalHub s ℓ₁ ℓ₂ la u vo a b X₁ := by simp [petalHub]
  simp only [List.mem_cons] at he
  rcases he with h | h | h | h | h | h | h | h
  · rw [h]; exact H.outer_name hc (p := (ℓ₁,false)) (by simp [copyNode])
  · rw [h]; exact H.outer_name hc (p := (ℓ₂,false)) (by simp [copyNode])
  · rw [h]; exact H.outer_name hc (p := (la,false)) (by simp [copyNode])
  · rw [h]; exact H.outer_name hs (p := (u,true)) (by simp [stripNode])
  · rw [h]; exact H.outer_name hs (p := (vo,false)) (by simp [stripNode])
  · rw [h]; exact H.outer_name hk (p := (a,false)) (by simp [cornerNode])
  · rw [h]; exact H.outer_name hk (p := (b,false)) (by simp [cornerNode])
  · exact H.outer_name hc (p := (e,false)) (by simp [copyNode,h])

/-- The outer ribbon is not internal. -/
theorem bd_out (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    ∀ q ∈ [(u,false)], q.1 ∉ IO := by
  intro q hq hI
  rw [List.mem_singleton] at hq
  subst hq
  exact (H.internal_away hI).1 rfl

/-- The rows of the interior together with the reversed boundary are plane. -/
theorem plane (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    PlanarRows (Oold.map Prod.snd ++ [([(u,false)].map Direct.mate).reverse]) :=
  planarRows_of_diskOn H.ports H.nodup H.bd_out (by simp) H.disk

/-- The rows of the interior are joined at the boundary. -/
theorem joined (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    RowsJoined (Oold.map Prod.snd) [(u,false)] := by
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp
    (H.ports.symm.subset (List.mem_append_right _ (List.mem_singleton_self _)))
  exact FoldedExtraction.rowsJoined_single ⟨v.2,List.mem_map_of_mem hv,hp⟩

/-- The ribbons the rest reads are names of the drawing, none of them internal to the interior. -/
theorem restNames (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    ∀ e ∈ portList Z, e ∈ mL.2.1.map Prod.fst ∧ e ∉ IO := by
  intro e he
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp he
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  exact ⟨H.wf.ports v (H.before.symm.subset (List.mem_append_right _ hv)) p hp',
    fun hI => (H.internal_away hI).2 v (List.mem_append_right _ hv) p hp' rfl⟩

/-- The ribbons of the hub region and the born wire are distinct. -/
theorem gather_distinct (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    [ℓ₁,la,sweepName base 6 0,u,vo,ℓ₂,a,b].Nodup := by
  have rNot : sweepName base 6 0 ∉ [ℓ₁,la,u,vo,ℓ₂,a,b] := by
    intro h
    refine H.fresh (H.hub_names _ ?_).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  exact (List.perm_middle (l₁ := [ℓ₁,la])).nodup_iff.mpr (List.nodup_cons.mpr ⟨rNot,H.distinct⟩)

/-- The other legs of the hub COPY node are not the ribbons of the loop, nor the born wire. -/
theorem gather_apart (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    ∀ e ∈ X₁, e ∉ [ℓ₁,la,sweepName base 6 0,u] ∧ e ∉ ([] : List ℕ) := by
  intro e he
  refine ⟨fun h => ?_,List.not_mem_nil⟩
  have h1 := H.apart e he
  have h2 : e ≠ sweepName base 6 0 := fun h' => H.fresh (h' ▸ (H.hub_names e (by simp [he])).1)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h h1
  tauto

/-- The bundled drawing reads the region of the transparent loop and the rest. -/
theorem clear_hn (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    mL.2.2.Perm (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ [] Oold ++ (cornerNode (T.L.corner s) ℓ₂ a b :: Z)) :=
  H.before.trans (petalHub_clear_perm _ _ _ Oold Z)

/-- The ribbons of the cleared region are distinct. -/
theorem clear_distinct (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    [ℓ₁,la,u,vo,ℓ₂].Nodup :=
  List.Nodup.sublist (List.sublist_append_left [ℓ₁,la,u,vo,ℓ₂] [a,b]) H.distinct

/-- The other legs of the hub are not loop ribbons and not internal. -/
theorem clear_apart (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    ∀ e ∈ X₁, e ∉ [ℓ₁,la,u] ∧ e ∉ IO :=
  fun e he => ⟨H.apart e he,(H.hub_names e (by simp [he])).2⟩

/-- The internal ribbons are not ribbons of the cleared region. -/
theorem clear_io_apart (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    ∀ e ∈ IO, e ∉ [ℓ₁,la,u,vo,ℓ₂] := by
  intro e he hm
  refine (H.hub_names e ?_).2 he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm ⊢
  tauto

end PetalFuseHyps

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The gathered drawing of the petal** (for Lemma 14.13): the interior fused into one owner on the
outer ribbon `u` of the loop, and the vacuum `ω` of its factor on the bank of the shore unglued onto the born wire `r`
through the current cup of `ω` (the factor `fb` first on the shore `true`, the factor `fa` last on the shore `false`).
-/
def gatherWrite (m : Macro) (O : List MacroVertex) (IO : List ℕ) (u : ℕ) (s : Bool) (ω r : ℕ) : Macro :=
  match s with
  | true => unglueWriteFirst (X.fuseWrite m O IO [(u,false)]) (X.fusedOwner m O IO [(u,false)])
      (X.vexprE (X.fuseF m O IO [(u,false)]) (X.fusedNode m O IO [(u,false)]).2.fa)
      (X.fusedNode m O IO [(u,false)]).2.map (X.currentCup ω) ω (X.fuseF m O IO [(u,false)]).e₀
      ((X.fuseF m O IO [(u,false)]).letter (X.vacLetter ω) true) r
  | false => unglueWriteLast (X.fuseWrite m O IO [(u,false)]) (X.fusedOwner m O IO [(u,false)])
      (X.vexprE (X.fuseF m O IO [(u,false)]) (X.fusedNode m O IO [(u,false)]).2.fb)
      (X.fusedNode m O IO [(u,false)]).2.map (X.currentCup ω) ω (X.fuseF m O IO [(u,false)]).e₀
      ((X.fuseF m O IO [(u,false)]).letter (X.vacLetter ω) true) r

/-- **The owner of the gathered interior**: the fused owner with its factor on the bank of the shore unglued, reading
the born wire `r` flagged through the current cup of `ω`. -/
def gatherOwner (m : Macro) (O : List MacroVertex) (IO : List ℕ) (u : ℕ) (s : Bool) (ω r : ℕ) : MacroVertex :=
  match s with
  | true => (.inr (unglueFirst (X.currentCup ω) (X.fuseF m O IO [(u,false)]).e₀
      ((X.fuseWrite m O IO [(u,false)]).1.length + 1)
      (X.vexprE (X.fuseF m O IO [(u,false)]) (X.fusedNode m O IO [(u,false)]).2.fa)
      (X.fusedNode m O IO [(u,false)]).2.map (X.fuseWrite m O IO [(u,false)]).1.length),[(r,true),(u,false)])
  | false => (.inr (unglueLast (X.currentCup ω) (X.fuseF m O IO [(u,false)]).e₀
      ((X.fuseWrite m O IO [(u,false)]).1.length + 1)
      (X.vexprE (X.fuseF m O IO [(u,false)]) (X.fusedNode m O IO [(u,false)]).2.fb)
      (X.fusedNode m O IO [(u,false)]).2.map ((X.fuseF m O IO [(u,false)]).letter (X.vacLetter ω) true)
      (X.fuseWrite m O IO [(u,false)]).1.length),[(u,false),(r,true)])

/-- The current of a vacuum, read either way, is a word based at the source one (for Lemma 14.13). -/
theorem vacLetter_pathChain {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) (b : Bool) :
    PathChain T.letterPath 1 [(X.vacLetter ω,b)] := by
  have h := X.vacBased s ω hω
  cases b <;> simp [PathChain,letterPathOf,h]

/-- **The current cup of a vacuum reads the genuine cup** of the one-letter word of its current (for Lemma 14.13). -/
theorem cup_entries {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) :
    ∀ u t, Valid T.alphabet.dim (WordNode.dualWord [(X.vacLetter ω,true)]) u →
      Valid T.alphabet.dim [(X.vacLetter ω,true)] t →
      T.alphabet.coupon (X.currentCup ω) [] (WordNode.dualWord [(X.vacLetter ω,true)] ++ [(X.vacLetter ω,true)])
        (u ++ t) [] = if t = u.reverse then 1 else 0 := by
  intro u t vu vt
  have dw : WordNode.dualWord [(X.vacLetter ω,true)] = [(X.vacLetter ω,false)] := rfl
  rw [dw] at vu
  obtain ⟨a, rfl, ha⟩ : ∃ a, u = [a] ∧ a < T.alphabet.dim (X.vacLetter ω) := by
    rcases vu with _ | ⟨h₁, _ | _⟩
    exact ⟨_, rfl, h₁⟩
  obtain ⟨b', rfl, hb'⟩ : ∃ b', t = [b'] ∧ b' < T.alphabet.dim (X.vacLetter ω) := by
    rcases vt with _ | ⟨h₁, _ | _⟩
    exact ⟨_, rfl, h₁⟩
  have hold := (X.cupOld s ω hω).1
  rw [T.alphabet_coupon_old hold]
  have hd : T.alphabet.dim (X.vacLetter ω) = T.old.dim (X.vacLetter ω) := T.dim_old (X.letterOld s ω hω)
  have e := X.cupEntry s ω hω a b' (by rw [← hd]; exact ha) (by rw [← hd]; exact hb')
  rw [dw, List.singleton_append, List.cons_append, List.nil_append, List.reverse_singleton, e]
  by_cases h : a = b'
  · subst h; simp
  · have h' : ¬[b'] = [a] := fun e => h (List.singleton_inj.mp e).symm
    simp [h, h']

variable {X}

/-- **A factor of the other bank is natural for the strand of a shore** (Lemma 14.20): the identity
of the empty word or the
coupon of a vacuum of the other bank on its current. -/
theorem factorNatural_vexprE {F : FuseAddrs} {ws : WordProgram} (empty : ws.word F.e₀ = [])
    (letter : ∀ s, ∀ ω ∈ T.vacua s, ∀ bb, ws.word (F.letter (X.vacLetter ω) bb) = [(X.vacLetter ω,bb)])
    (s : Bool) (o : Option ℕ) (h : T.VacuumFactor ws (!s) (X.vexprE F o)) : T.FactorNatural ws s (X.vexprE F o) := by
  cases o with
  | none => exact Or.inl ⟨F.e₀,rfl,empty⟩
  | some ω =>
    rcases h with ⟨w,hw,-⟩ | ⟨l,hl,x,y,hxy⟩
    · cases hw
    · simp only [vexprE,Expr.coupon.injEq] at hxy
      have hω : ω ∈ T.vacua (!s) := by rw [hxy.1]; exact hl
      refine Or.inr (Or.inr ⟨ω,hω,F.e₀,F.letter (X.vacLetter ω) true,rfl,empty,fun l' hl' => ?_⟩)
      rw [letter (!s) ω hω true,List.mem_singleton] at hl'
      subst hl'
      exact X.letterOld _ ω hω

variable (X) in
/-- **The fused interior of the petal** (Section 14): the fusion of the interior on `u` multiplies the value by
its scale, a unit; the fused drawing is well formed, typed from the bundled drawing and plane with it; it reads the
fused owner on `u`, the hub region and the rest, keeps the words of the hub region and has no ribbon at the born wire;
the owner is `J (f_B ⊗ f_A)` with vacuum factors `f_B` of the bank `true` and `f_A` of the bank `false` on their
currents, `J` typed and natural for both strands on the word of `u`; the value of the interior is the scale times the
owner state at the colour of `u`. -/
structure PetalFused (R : RouteTyping) (mL : Macro) (s : Bool) (ℓ₁ ℓ₂ la u vo a b : ℕ) (X₁ IO : List ℕ)
    (Oold Z : List MacroVertex) (base : ℕ) : Prop where
  value : macroDenote T.alphabet mL = (X.fusedNode mL Oold IO [(u,false)]).2.scale *
    macroDenote T.alphabet (X.fuseWrite mL Oold IO [(u,false)])
  scale : (X.fusedNode mL Oold IO [(u,false)]).2.scale ≠ 0
  wf : (X.fuseWrite mL Oold IO [(u,false)]).WellFormed
  nodes : (X.fuseWrite mL Oold IO [(u,false)]).2.2.Perm
    ((X.fusedOwner mL Oold IO [(u,false)]) :: (T.petalHub s ℓ₁ ℓ₂ la u vo a b X₁ ++ Z))
  row : (X.fusedOwner mL Oold IO [(u,false)]).2 = [(u,false)]
  typed : TypedStep T R mL (X.fuseWrite mL Oold IO [(u,false)])
  ownerTyped : NodeTypedAt T R (X.fuseWrite mL Oold IO [(u,false)]) (X.fusedOwner mL Oold IO [(u,false)])
  planar : mL.toMap.IsPlanar → (X.fuseWrite mL Oold IO [(u,false)]).toMap.IsPlanar
  empty : (X.fuseWrite mL Oold IO [(u,false)]).1.word (X.fuseF mL Oold IO [(u,false)]).e₀ = []
  letter : ∀ s', ∀ ω ∈ T.vacua s', ∀ bb,
    (X.fuseWrite mL Oold IO [(u,false)]).1.word ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) bb) =
      [(X.vacLetter ω,bb)]
  fresh : sweepName base 6 0 ∉ (X.fuseWrite mL Oold IO [(u,false)]).2.1.map Prod.fst
  wordU : macroWord (X.fuseWrite mL Oold IO [(u,false)]) u = macroWord mL u
  oldU : ∀ l ∈ macroWord mL u, l.1 ∈ T.oldLetters
  keep : ∀ G : Macro, (∀ e ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.1.map Prod.fst,
      macroWord G e = macroWord (X.fuseWrite mL Oold IO [(u,false)]) e) →
    ∀ e ∈ mL.2.1.map Prod.fst, e ∉ IO → macroWord G e = macroWord mL e
  names : ∀ G : Macro, (∀ e, e ∈ G.2.1.map Prod.fst ↔
      e ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.1.map Prod.fst ∨ e = sweepName base 6 0) →
    ∀ e ∈ G.2.1.map Prod.fst, e ∈ mL.2.1.map Prod.fst ∨ ∃ j, e = sweepName base 6 j
  factorB : T.VacuumFactor (X.fuseWrite mL Oold IO [(u,false)]).1 true
    (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb)
  factorA : T.VacuumFactor (X.fuseWrite mL Oold IO [(u,false)]).1 false
    (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa)
  natural : ∀ s', IsNaturalMap T.alphabet.dim T.q (T.pass s')
    ((X.fusedNode mL Oold IO [(u,false)]).2.map.src (X.fuseWrite mL Oold IO [(u,false)]).1)
    ((X.fusedNode mL Oold IO [(u,false)]).2.map.tgt (X.fuseWrite mL Oold IO [(u,false)]).1)
    ((X.fusedNode mL Oold IO [(u,false)]).2.map.eval T.alphabet (X.fuseWrite mL Oold IO [(u,false)]).1)
  mapTyped : (X.fusedNode mL Oold IO [(u,false)]).2.map.Typed (X.fuseWrite mL Oold IO [(u,false)]).1
  mapSrc : (X.fusedNode mL Oold IO [(u,false)]).2.map.src (X.fuseWrite mL Oold IO [(u,false)]).1 =
    (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb).tgt
        (X.fuseWrite mL Oold IO [(u,false)]).1 ++
      (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa).tgt
        (X.fuseWrite mL Oold IO [(u,false)]).1
  srcB : (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb).src
    (X.fuseWrite mL Oold IO [(u,false)]).1 = []
  srcA : (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa).src
    (X.fuseWrite mL Oold IO [(u,false)]).1 = []
  mapTgt : (X.fusedNode mL Oold IO [(u,false)]).2.map.tgt (X.fuseWrite mL Oold IO [(u,false)]).1 = macroWord mL u
  region : ∀ c : ℕ → List ℕ, Valid T.alphabet.dim (macroWord mL u) (c u) →
    regionValue T.alphabet mL.1 (macroWord mL) IO Oold c =
      (X.fusedNode mL Oold IO [(u,false)]).2.scale *
        (X.ownerRecipe (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2).eval T.alphabet
          (X.fuseWrite mL Oold IO [(u,false)]).1 (c u) []

/-- **The fusion of the interior of the petal** (for Lemma 14.13): the facts of the fused interior from
the interior before the gather. -/
theorem petalFused (R : RouteTyping) (FR : X.FuseRouteTyped R) {mL : Macro} {s : Bool}
    {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ} {Oold Z : List MacroVertex} {base : ℕ}
    (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) :
    X.PetalFused R mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base := by
  obtain ⟨val,scaleNe,wf₁,nodes₁,rowEq,nf,rt,tr,ext,names₁,words₁,region⟩ := X.fuseWrite_spec mL Oold IO [(u,false)]
    H.wf H.hn H.kinds H.ports H.nodup H.bd_out (by simp) H.in_names H.oldBased H.plane H.joined
  have fits := X.fuseWrite_fits mL Oold IO [(u,false)] H.wf H.hn H.in_names H.oldBased
  have typed₁ := X.fuseWrite_typed R FR mL Oold IO [(u,false)] H.wf H.hn H.ports H.nodup H.bd_out H.typed H.oldNodes
    wf₁ rowEq rt tr
  have owner₁ := X.fusedOwner_typed R FR mL Oold IO [(u,false)] H.wf H.hn H.typed H.oldNodes wf₁ rowEq rt tr
  obtain ⟨uName,uOut⟩ := H.hub_names u (by simp)
  have wu₁ : macroWord (X.fuseWrite mL Oold IO [(u,false)]) u = macroWord mL u := words₁ u uName uOut
  have inside : ∀ v ∈ Oold, ∀ recipe, v.1 = .inr recipe → recipe.Within mL.1.length := fun v hv recipe hr =>
    H.wf.recipes v (H.hn.symm.subset (List.mem_append_left _ hv)) recipe hr
  obtain ⟨vb,va,J,eR,hvb,hva,natJ⟩ := nf
  simp only [ownerRecipe,Expr.comp.injEq,Expr.tensor.injEq] at eR
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eR
  obtain ⟨⟨⟨-,-⟩,tJ,hft⟩,hsrc0,htgt0⟩ := rt
  have hsrcs := List.append_eq_nil_iff.mp
    (show (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb).src
      (X.fuseWrite mL Oold IO [(u,false)]).1 ++
      (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa).src
        (X.fuseWrite mL Oold IO [(u,false)]).1 = [] from hsrc0)
  refine
    { value := val, scale := scaleNe, wf := wf₁, nodes := nodes₁.trans List.perm_append_comm, row := rowEq,
      typed := typed₁, ownerTyped := owner₁.1,
      planar := fun planar => X.fuseWrite_isPlanar mL Oold IO [(u,false)] H.wf H.hn H.ports H.nodup H.bd_out
        (by simp) rowEq H.disk planar,
      empty := fits.empty, letter := fits.letter, fresh := fun h => H.fresh ((names₁ _).mp h).1, wordU := wu₁,
      oldU := (H.oldBased u (by simp)).1, keep := ?_, names := ?_, factorB := hvb, factorA := hva,
      natural := natJ, mapTyped := tJ, mapSrc := hft.symm, srcB := hsrcs.1, srcA := hsrcs.2, mapTgt := ?_,
      region := ?_ }
  · intro G hG e he hI
    exact (hG e ((names₁ e).mpr ⟨he,hI⟩)).trans (words₁ e he hI)
  · intro G hG e he
    rcases (hG e).mp he with h | h
    · exact Or.inl ((names₁ e).mp h).1
    · exact Or.inr ⟨0,h⟩
  · have e : (X.fusedNode mL Oold IO [(u,false)]).2.map.tgt (X.fuseWrite mL Oold IO [(u,false)]).1 =
        [(u,false)].flatMap (portWord (macroWord (X.fuseWrite mL Oold IO [(u,false)]))) := htgt0
    rw [e]
    simp [portWord,wu₁]
  · intro c vc
    have e2 : regionValue T.alphabet mL.1 (macroWord mL) IO Oold c =
        regionValue T.alphabet (X.fuseWrite mL Oold IO [(u,false)]).1 (macroWord mL) IO Oold c := by
      rw [ext,regionValue_ws_append T.alphabet _ _ _ IO Oold _ inside]
    have hc : [(u,false)].flatMap (portColour c) = c u := by simp [portColour]
    rw [e2,region c (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact vc),hc]

/-- **The gather of the petal on the shore `false`** (Section 14): the vacuum `ω` of the bank `false`, the
last factor of the fused owner, unglued onto the born wire `sweepName base 6 0`. -/
theorem petalGather_last [CharZero K] (R : RouteTyping) (FR : X.FuseRouteTyped R)
    {mL : Macro} {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ} {Oold Z : List MacroVertex} {base : ℕ}
    (H : T.PetalFuseHyps R X mL false ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) {ω : ℕ}
    (hfa : (X.fusedNode mL Oold IO [(u,false)]).2.fa = some ω) :
    ∃ sc : Kˣ, (sc : K) = (X.fusedNode mL Oold IO [(u,false)]).2.scale ∧
      T.PetalGather R mL (X.gatherWrite mL Oold IO u false ω (sweepName base 6 0)) false X ω ℓ₁ ℓ₂ la u vo
        (sweepName base 6 0) a b X₁ [] Oold [X.gatherOwner mL Oold IO u false ω (sweepName base 6 0)] Z
        (macroWord mL u) base sc ∧
      (∀ e ∈ mL.2.1.map Prod.fst, e ∉ IO →
        macroWord (X.gatherWrite mL Oold IO u false ω (sweepName base 6 0)) e = macroWord mL e) ∧
      (mL.toMap.IsPlanar → (X.gatherWrite mL Oold IO u false ω (sweepName base 6 0)).toMap.IsPlanar) := by
  have P := petalFused R FR H
  have hωv : ω ∈ T.vacua false := by
    have hva := P.factorA
    rw [hfa] at hva
    rcases hva with ⟨w,hw,-⟩ | ⟨l,hl,x,y,hxy⟩
    · cases hw
    · simp only [vexprE,Expr.coupon.injEq] at hxy
      rw [hxy.1]; exact hl
  have letterWord := P.letter false ω hωv true
  have hv : (X.fusedOwner mL Oold IO [(u,false)]).1 = .inr (.comp
      (.tensor (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb)
        (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀ ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)))
      (X.fusedNode mL Oold IO [(u,false)]).2.map) := by
    show Sum.inr (X.ownerRecipe _ _) = _
    rw [ownerRecipe,hfa]
    rfl
  have hsrc : (X.fusedNode mL Oold IO [(u,false)]).2.map.src (X.fuseWrite mL Oold IO [(u,false)]).1 =
      (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb).tgt
          (X.fuseWrite mL Oold IO [(u,false)]).1 ++
        (X.fuseWrite mL Oold IO [(u,false)]).1.word ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) := by
    rw [P.mapSrc,hfa]
    rfl
  have htgt : (X.fusedNode mL Oold IO [(u,false)]).2.map.tgt (X.fuseWrite mL Oold IO [(u,false)]).1 =
      (X.fusedOwner mL Oold IO [(u,false)]).2.flatMap (portWord (macroWord (X.fuseWrite mL Oold IO [(u,false)]))) := by
    rw [P.mapTgt,P.row]
    simp [portWord,P.wordU]
  have hκ : ∀ u' t, Valid T.alphabet.dim (WordNode.dualWord ((X.fuseWrite mL Oold IO [(u,false)]).1.word
        ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))) u' →
      Valid T.alphabet.dim ((X.fuseWrite mL Oold IO [(u,false)]).1.word
        ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)) t →
      T.alphabet.coupon (X.currentCup ω) [] (WordNode.dualWord ((X.fuseWrite mL Oold IO [(u,false)]).1.word
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)) ++
          (X.fuseWrite mL Oold IO [(u,false)]).1.word ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
        (u' ++ t) [] = if t = u'.reverse then 1 else 0 := by
    rw [letterWord]; exact X.cup_entries hωv
  have hone : ((X.fuseWrite mL Oold IO [(u,false)]).1.word
      ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)).length = 1 := by
    rw [letterWord]; rfl
  obtain ⟨val₂,wfG,nodesG,-,wrG,namesG,wordsG⟩ :=
    unglueWriteLast_spec T.alphabet _ P.wf P.nodes hv P.empty P.srcB hsrc htgt P.fresh hκ hone
  have I := unglueWriteLast_interior _ P.wf P.nodes false hv P.row P.empty P.srcB hsrc htgt P.fresh P.mapTyped
    (factorNatural_vexprE P.empty P.letter false _ P.factorB) (P.natural false) (by rw [P.wordU]; exact P.oldU)
    (by rw [letterWord]; simpa using X.letterOld false ω hωv) hκ hone
  rw [letterWord,P.wordU] at I
  have typedG := TypedStep.trans T P.typed (unglueWriteLast_typed R _ P.wf P.nodes hv hsrc P.fresh P.ownerTyped
    (fun h => by rw [letterWord]; exact FR.vac false ω hωv h) (T.vacuaOld false ω hωv) P.empty (X.cupOld false ω hωv).1
    (fun h => by rw [letterWord]; exact FR.cup false ω hωv h) hone)
  rw [P.row] at nodesG
  refine ⟨Units.mk0 _ P.scale,rfl,⟨H.before,nodesG.trans (petalHub_fold_perm _ _ _ _ _ Z),?_,wfG,typedG,hωv,I,
    wrG.trans letterWord,fun e he => P.keep _ wordsG e (H.hub_names e (List.mem_append_left X₁ he)).1
      (H.hub_names e (List.mem_append_left X₁ he)).2,H.gather_distinct,H.gather_apart,
      fun e he => absurd he List.not_mem_nil,
    P.names _ namesG⟩,fun e he hI => P.keep _ wordsG e he hI,fun planar => unglueWriteLast_isPlanar _ P.wf P.nodes
      (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb)
      (X.fusedNode mL Oold IO [(u,false)]).2.map (X.currentCup ω) ω (X.fuseF mL Oold IO [(u,false)]).e₀
      ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) (sweepName base 6 0) P.fresh (P.planar planar)⟩
  rw [P.value,val₂,Units.val_mk0]
  rfl

/-- **The gather of the petal on the shore `true`** (Section 14): the vacuum `ω` of the bank `true`, the
first factor of the fused owner, unglued onto the born wire `sweepName base 6 0`. -/
theorem petalGather_first [CharZero K] (R : RouteTyping) (FR : X.FuseRouteTyped R)
    {mL : Macro} {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ} {Oold Z : List MacroVertex} {base : ℕ}
    (H : T.PetalFuseHyps R X mL true ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) {ω : ℕ}
    (hfb : (X.fusedNode mL Oold IO [(u,false)]).2.fb = some ω) :
    ∃ sc : Kˣ, (sc : K) = (X.fusedNode mL Oold IO [(u,false)]).2.scale ∧
      T.PetalGather R mL (X.gatherWrite mL Oold IO u true ω (sweepName base 6 0)) true X ω ℓ₁ ℓ₂ la u vo
        (sweepName base 6 0) a b X₁ [] Oold [X.gatherOwner mL Oold IO u true ω (sweepName base 6 0)] Z
        (macroWord mL u) base sc ∧
      (∀ e ∈ mL.2.1.map Prod.fst, e ∉ IO →
        macroWord (X.gatherWrite mL Oold IO u true ω (sweepName base 6 0)) e = macroWord mL e) ∧
      (mL.toMap.IsPlanar → (X.gatherWrite mL Oold IO u true ω (sweepName base 6 0)).toMap.IsPlanar) := by
  have P := petalFused R FR H
  have hωv : ω ∈ T.vacua true := by
    have hvb := P.factorB
    rw [hfb] at hvb
    rcases hvb with ⟨w,hw,-⟩ | ⟨l,hl,x,y,hxy⟩
    · cases hw
    · simp only [vexprE,Expr.coupon.injEq] at hxy
      rw [hxy.1]; exact hl
  have letterWord := P.letter true ω hωv true
  have hv : (X.fusedOwner mL Oold IO [(u,false)]).1 = .inr (.comp
      (.tensor (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
        (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa))
      (X.fusedNode mL Oold IO [(u,false)]).2.map) := by
    show Sum.inr (X.ownerRecipe _ _) = _
    rw [ownerRecipe,hfb]
    rfl
  have hsrc : (X.fusedNode mL Oold IO [(u,false)]).2.map.src (X.fuseWrite mL Oold IO [(u,false)]).1 =
      (X.fuseWrite mL Oold IO [(u,false)]).1.word ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) ++
        (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa).tgt
          (X.fuseWrite mL Oold IO [(u,false)]).1 := by
    rw [P.mapSrc,hfb]
    rfl
  have htgt : (X.fusedNode mL Oold IO [(u,false)]).2.map.tgt (X.fuseWrite mL Oold IO [(u,false)]).1 =
      (X.fusedOwner mL Oold IO [(u,false)]).2.flatMap (portWord (macroWord (X.fuseWrite mL Oold IO [(u,false)]))) := by
    rw [P.mapTgt,P.row]
    simp [portWord,P.wordU]
  have hκ : ∀ u' t, Valid T.alphabet.dim (WordNode.dualWord ((X.fuseWrite mL Oold IO [(u,false)]).1.word
        ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))) u' →
      Valid T.alphabet.dim ((X.fuseWrite mL Oold IO [(u,false)]).1.word
        ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)) t →
      T.alphabet.coupon (X.currentCup ω) [] (WordNode.dualWord ((X.fuseWrite mL Oold IO [(u,false)]).1.word
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)) ++
          (X.fuseWrite mL Oold IO [(u,false)]).1.word ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
        (u' ++ t) [] = if t = u'.reverse then 1 else 0 := by
    rw [letterWord]; exact X.cup_entries hωv
  have hone : ((X.fuseWrite mL Oold IO [(u,false)]).1.word
      ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)).length = 1 := by
    rw [letterWord]; rfl
  obtain ⟨val₂,wfG,nodesG,-,wrG,namesG,wordsG⟩ :=
    unglueWriteFirst_spec T.alphabet _ P.wf P.nodes hv P.empty hsrc P.fresh hκ hone
  have I := unglueWriteFirst_interior _ P.wf P.nodes true hv P.row P.empty hsrc htgt P.fresh P.mapTyped
    (factorNatural_vexprE P.empty P.letter true _ P.factorA) (P.natural true) (by rw [P.wordU]; exact P.oldU)
    (by rw [letterWord]; simpa using X.letterOld true ω hωv) hκ hone
  rw [letterWord,P.wordU] at I
  have typedG := TypedStep.trans T P.typed (unglueWriteFirst_typed R _ P.wf P.nodes hv hsrc P.fresh P.ownerTyped
    (fun h => by rw [letterWord]; exact FR.vac true ω hωv h) (T.vacuaOld true ω hωv) P.empty (X.cupOld true ω hωv).1
    (fun h => by rw [letterWord]; exact FR.cup true ω hωv h) hone)
  rw [P.row] at nodesG
  refine ⟨Units.mk0 _ P.scale,rfl,⟨H.before,nodesG.trans (petalHub_fold_perm _ _ _ _ _ Z),?_,wfG,typedG,hωv,I,
    wrG.trans letterWord,fun e he => P.keep _ wordsG e (H.hub_names e (List.mem_append_left X₁ he)).1
      (H.hub_names e (List.mem_append_left X₁ he)).2,H.gather_distinct,H.gather_apart,
      fun e he => absurd he List.not_mem_nil,
    P.names _ namesG⟩,fun e he hI => P.keep _ wordsG e he hI,fun planar => unglueWriteFirst_isPlanar _ P.wf P.nodes
      (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa)
      (X.fusedNode mL Oold IO [(u,false)]).2.map (X.currentCup ω) ω (X.fuseF mL Oold IO [(u,false)]).e₀
      ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) (sweepName base 6 0) P.fresh (P.planar planar)⟩
  rw [P.value,val₂,Units.val_mk0]
  rfl

/-- **The gather of the petal** (for Lemma 14.13): when the fused owner of the interior has a vacuum
`ω` on the bank of the shore, the gathered drawing is a gather of the bundled drawing for the fold, its unit the scale
of the fusion, its interior the unglued owner on `u` and the born wire `sweepName base 6 0`, plane when the bundled
drawing is. -/
theorem petalGather_fold [CharZero K] (R : RouteTyping) (FR : X.FuseRouteTyped R)
    {mL : Macro} {s : Bool} {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ} {Oold Z : List MacroVertex} {base : ℕ}
    (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) {ω : ℕ}
    (hω : (X.fusedNode mL Oold IO [(u,false)]).2.bankFactor s = some ω) :
    ∃ sc : Kˣ, (sc : K) = (X.fusedNode mL Oold IO [(u,false)]).2.scale ∧
      T.PetalGather R mL (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)) s X ω ℓ₁ ℓ₂ la u vo
        (sweepName base 6 0) a b X₁ [] Oold [X.gatherOwner mL Oold IO u s ω (sweepName base 6 0)] Z (macroWord mL u)
        base sc ∧
      (∀ e ∈ mL.2.1.map Prod.fst, e ∉ IO →
        macroWord (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)) e = macroWord mL e) ∧
      (mL.toMap.IsPlanar → (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).toMap.IsPlanar) := by
  cases s with
  | false => exact petalGather_last R FR H hω
  | true => exact petalGather_first R FR H hω

/-- **The interior of the petal is transparent when the fused owner has no vacuum on the bank of the shore**
(for Lemma 14.13): the value of the interior is the scale of the fusion times the owner state
`J (f_B ⊗ f_A)`, whose factor on the bank of the shore is empty, so it is natural for the strand of the shore; the
interior, the COPY node and the loop strip are the transparent interior of the bundled drawing. -/
theorem petalGather_clear [CharZero K] (R : RouteTyping) (FR : X.FuseRouteTyped R)
    {mL : Macro} {s : Bool} {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ} {Oold Z : List MacroVertex} {base : ℕ}
    (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base)
    (hω : (X.fusedNode mL Oold IO [(u,false)]).2.bankFactor s = none) :
    T.PetalClearInterior mL s ℓ₁ ℓ₂ la u vo X₁ IO Oold (cornerNode (T.L.corner s) ℓ₂ a b :: Z) (macroWord mL u) := by
  have P := petalFused R FR H
  have hfac : T.FactorNatural (X.fuseWrite mL Oold IO [(u,false)]).1 s
      (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb) ∧
      T.FactorNatural (X.fuseWrite mL Oold IO [(u,false)]).1 s
        (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa) := by
    cases s with
    | true =>
      have hfb : (X.fusedNode mL Oold IO [(u,false)]).2.fb = none := hω
      refine ⟨?_,factorNatural_vexprE P.empty P.letter true _ P.factorA⟩
      rw [hfb]
      exact Or.inl ⟨_,rfl,P.empty⟩
    | false =>
      have hfa : (X.fusedNode mL Oold IO [(u,false)]).2.fa = none := hω
      refine ⟨factorNatural_vexprE P.empty P.letter false _ P.factorB,?_⟩
      rw [hfa]
      exact Or.inl ⟨_,rfl,P.empty⟩
  have nat : IsNaturalState T.alphabet.dim T.q (T.pass s) (macroWord mL u)
      (fun y => (X.ownerRecipe (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2).eval T.alphabet
        (X.fuseWrite mL Oold IO [(u,false)]).1 y []) := by
    have := ownerState_natural hfac.1 hfac.2 P.mapTyped P.mapSrc (P.natural s)
    rw [P.mapTgt] at this
    exact this
  have point : ∀ (c : ℕ → List ℕ) (y : List ℕ), Valid T.alphabet.dim (macroWord mL u) y →
      regionValue T.alphabet mL.1 (macroWord mL) IO Oold (Function.update c u y) =
        (X.fusedNode mL Oold IO [(u,false)]).2.scale *
          (X.ownerRecipe (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2).eval T.alphabet
            (X.fuseWrite mL Oold IO [(u,false)]).1 y [] := by
    intro c y vy
    have := P.region (Function.update c u y) (by rw [Function.update_self]; exact vy)
    rwa [Function.update_self] at this
  refine ⟨H.clear_hn,⟨portList_of_ports H.ports,H.nodup,fun c => ?_,H.disk⟩,H.clear_distinct,H.clear_apart,
    H.clear_io_apart⟩
  refine T.isNaturalState_old_dim P.oldU ?_
  intro i j hi hj y' vy'
  have hnat : sumOver T.alphabet.dim (macroWord mL u) (fun y => wordBlock T.q (T.pass s) (macroWord mL u) j i y' y *
      (X.ownerRecipe (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2).eval T.alphabet
        (X.fuseWrite mL Oold IO [(u,false)]).1 y []) =
      if j = i then
        (X.ownerRecipe (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2).eval T.alphabet
          (X.fuseWrite mL Oold IO [(u,false)]).1 y' [] else 0 := nat i j hi hj y' vy'
  have e3 : sumOver T.alphabet.dim (macroWord mL u) (fun y => wordBlock T.q (T.pass s) (macroWord mL u) j i y' y *
      regionValue T.alphabet mL.1 (macroWord mL) IO Oold (Function.update c u y)) =
      (X.fusedNode mL Oold IO [(u,false)]).2.scale * sumOver T.alphabet.dim (macroWord mL u)
        (fun y => wordBlock T.q (T.pass s) (macroWord mL u) j i y' y *
          (X.ownerRecipe (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2).eval T.alphabet
            (X.fuseWrite mL Oold IO [(u,false)]).1 y []) := by
    rw [← sumOver_mul_left]
    exact sumOver_congr _ _ fun y vy => by rw [point c y vy]; ring
  show sumOver T.alphabet.dim (macroWord mL u) (fun y => wordBlock T.q (T.pass s) (macroWord mL u) j i y' y *
      regionValue T.alphabet mL.1 (macroWord mL) IO Oold (Function.update c u y)) =
    if j = i then regionValue T.alphabet mL.1 (macroWord mL) IO Oold (Function.update c u y') else 0
  rw [e3,hnat,point c y' vy']
  split_ifs <;> simp

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
