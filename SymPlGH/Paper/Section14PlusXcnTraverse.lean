module

public import SymPlGH.Paper.Section14PlusXcnRotMap
public import SymPlGH.Paper.Section14PlusXcnDetNode
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetBelow

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- A disc taken as a body has one extra tensor step in all three lists. -/
private theorem xcn_both {gs : List GeomEntry} {E : List LetterEntry} {cs : List CupRow}
    {d : Option (Disc Letter (Piece P))} {b : Option (Body Letter (Piece P))}
    (h : CrossLetterPack Cat K r gs E cs) :
    (∀ Δ, d = some Δ → CrossLetterPack Cat K r gs E cs) ∧
    (∀ bd, b = some bd → CrossLetterPack Cat K r (prefE [Step.tens_l] gs)
      (prefL [Step.tens_l] E) (cupPrefR [Step.tens_l] cs)) :=
  ⟨fun _ _ => h, fun _ _ => h.pref _⟩

/-- A composite takes the body's entries at the right of the composition. -/
private theorem xcn_comp {na nm : NodeParts P} {gs : List GeomEntry} {E F : List LetterEntry}
    {cs : List CupRow} (hM : ∀ b, nm.body = some b → CrossLetterPack Cat K r gs E cs) :
    (∀ Δ, (compParts Cat r.program na nm).disc = some Δ →
      CrossLetterPack Cat K r (prefE [Step.compR] gs) (F ++ prefL [Step.compR] E) (cupPrefR [Step.compR] cs)) ∧
    (∀ b, (compParts Cat r.program na nm).body = some b →
      CrossLetterPack Cat K r (prefE [Step.tens_l] (prefE [Step.compR] gs))
        (prefL [Step.tens_l] (F ++ prefL [Step.compR] E)) (cupPrefR [Step.tens_l] (cupPrefR [Step.compR] cs))) := by
  unfold compParts
  rcases hl : na.port with _ | l <;> rcases hb : nm.body with _ | bm
  any_goals solve | simp
  exact xcn_both (((hM bm hb).pref _).mono (fun _ => List.mem_append_right _))

/-- A rotation inserts a row for every new wrap and prefixes the old entries. -/
private theorem xcn_rotate_pack (c₁ : List Item) (o : ℕ) {gs : List GeomEntry} {E F : List LetterEntry}
    {cs : List CupRow} (h : CrossLetterPack Cat K r gs E cs) :
    CrossLetterPack Cat K r (prefE (rotatePath c₁.length) gs ++ rotateE Cat r.program c₁ o)
      (F ++ prefL (rotatePath c₁.length) E)
      (cupPrefR (rotatePath c₁.length) cs ++ (List.range c₁.length).map fun t =>
        bandRow (rotatePath t ++ [Step.compL, Step.tens_r]) (o + 2*t) 0) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases h.pref (rotatePath c₁.length) _ he with ⟨c,hc,hp⟩ | hb
    · exact Or.inl ⟨c,List.mem_append_left _ hc,hp⟩
    · exact Or.inr (hb.mono (fun _ => List.mem_append_right _))
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    exact Or.inl ⟨_,List.mem_append_right _ (List.mem_map_of_mem ht),Or.inr rfl⟩

variable (Cat K r) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option maxHeartbeats 3400000 in
/-- Every entry of a reachable node has a matching cup row or has its letters read directly. -/
theorem Record.xcn_traverse (hshape : ExprsTgtShape r.exprs)
    (hb : Backward r.program) (wl : ℕ → Word)
    (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hplace : ∀ {i o p a n : ℕ}, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) →
      Record.XcnAt Cat K r leg cands a (Record.childOff Cat K r i [Step.compL] o) →
      Record.XcnAt Cat K r leg cands i o) :
    ∀ i o, WrapNodeAt Cat K r i o → Record.XcnAt Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o hw
  by_cases hi : i < r.exprs.length
  swap
  · unfold Record.XcnAt
    rw [partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hsome : ∀ E, r.exprs[i] = E → r.exprs[i]? = some E := fun E h => by rw [List.getElem?_eq_getElem hi, h]
  have hch : ∀ {E : ENode} {a : ℕ} {p : List Step}, r.exprs[i] = E → WrapChild E a p →
      a < i ∧ Record.envParts' Cat leg cands K r i a = Record.partsAt' Cat leg cands K r a ∧
      Record.XcnAt Cat K r leg cands a (Record.childOff Cat K r i p o) := by
    intro E a p hE h
    obtain ⟨hai, hwa⟩ := Record.childAt Cat K r hw (hsome E hE) h
    exact ⟨hai, by simp [Record.envParts', hai], ih a hai _ hwa⟩
  have hpe := partsAt'_eq_env Cat leg cands K r i hi
  cases heq : r.exprs[i] with
  | placeCup p a n => exact hplace hw (hsome _ heq) (hch heq .placeCup).2.2
  | rotMap tR tL j k => exact Record.xcn_rotMap Cat K r leg cands hw (hsome _ heq) (hch heq .rotMap).2.2
  | detached t w =>
    exact Record.xcn_detached Cat K r leg cands hw (hsome _ heq) hb wl hf ha (detEntBelow hbelow (hsome _ heq))
  | bend a k => exact absurd (List.mem_of_getElem? (hsome _ heq)) (hshape.noBend a k)
  | cup p =>
    unfold Record.XcnAt
    rw [Record.wrapEs', Record.bandRows, Record.letterEs']
    simp only [dite_eq_left hi, heq]
    constructor <;> intro _ _ e he
    · obtain rfl := List.mem_singleton.mp he
      exact Or.inl ⟨_, List.mem_singleton_self _, Or.inl rfl⟩
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      obtain rfl := List.mem_singleton.mp hf
      exact Or.inl ⟨_, List.mem_map_of_mem (List.mem_singleton_self _), Or.inl rfl⟩
  | juxt a b =>
    obtain ⟨hai, hea, hA1, hA2⟩ := hch heq .juxtL
    obtain ⟨hbi, heb, hB1, hB2⟩ := hch heq .juxtR
    unfold Record.XcnAt
    rw [hpe, Record.wrapEs', Record.bandRows, Record.letterEs']
    simp only [dite_eq_left hi, heq]
    rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hea, heb, dite_eq_left hai, dite_eq_left hbi]
    refine ⟨?_, ?_⟩
    · intro Δ hΔ
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨da,hda,db,hdb,-⟩ := hΔ
      exact ((hA1 da hda).pref _).append ((hB1 db hdb).pref _)
    · intro bd hbd
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
      obtain ⟨ba,hba,bb,hbb,-⟩ := hbd
      exact (hA2 ba hba).append ((hB2 bb hbb).pref _)
  | mtensor a b =>
    obtain ⟨hai, hea, hA1, hA2⟩ := hch heq .mtensorL
    obtain ⟨hbi, heb, hB1, hB2⟩ := hch heq .mtensorR
    unfold Record.XcnAt
    rw [hpe, Record.wrapEs', Record.bandRows, Record.letterEs']
    simp only [dite_eq_left hi, heq]
    rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hea, heb, dite_eq_left hai, dite_eq_left hbi]
    refine ⟨?_, ?_⟩
    · intro Δ hΔ
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨da,hda,db,hdb,-⟩ := hΔ
      exact ((hA1 da hda).pref _).append ((hB1 db hdb).pref _)
    · intro bd hbd
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
      obtain ⟨ba,hba,bb,hbb,-⟩ := hbd
      exact (hA2 ba hba).append ((hB2 bb hbb).pref _)
  | scalar s a =>
    obtain ⟨hai,hea,hA⟩ := hch heq .scalar
    unfold Record.XcnAt
    rw [hpe, Record.wrapEs', Record.bandRows, Record.letterEs']
    simp only [dite_eq_left hi, heq]
    rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hea, dite_eq_left hai]
    exact hA
  | apply m a =>
    obtain ⟨hmi, hem, -, hM2⟩ := hch heq .applyR
    unfold Record.XcnAt
    rw [hpe, Record.wrapEs', Record.bandRows, Record.letterEs']
    simp only [dite_eq_left hi, heq]
    rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hem, dite_eq_left hmi]
    exact xcn_comp hM2
  | mcomp a b =>
    obtain ⟨hai, hea, hA1, -⟩ := hch heq .mcompL
    obtain ⟨hbi, heb, -, hB2⟩ := hch heq .mcompR
    unfold Record.XcnAt
    rw [hpe, Record.wrapEs', Record.bandRows, Record.letterEs']
    simp only [dite_eq_left hi, heq]
    rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, regroupParts, hea, heb, dite_eq_left hai, dite_eq_left hbi]
    have hC := xcn_comp (Cat := Cat) (K := K) (r := r) (na := Record.partsAt' Cat leg cands K r a)
      (nm := Record.partsAt' Cat leg cands K r b)
      (F := innerL [Step.compL] (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
        (Record.childOff Cat K r i [Step.compL] o)).2.2) hB2
    generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
    generalize (Record.partsAt' Cat leg cands K r b).port = opb
    generalize (r.exprLegs K b).map Prod.snd = oT
    rcases oda with _ | da <;> rcases opb with _ | t <;> rcases oT with _ | T <;> dsimp only
    all_goals try exact hC
    by_cases hc : t.atoms = 0 ∧ GapsOK Cat r.program da T
    · simp only [ite_eq_left hc]
      exact xcn_both ((hA1 da rfl).mono (fun _ => List.mem_cons_of_mem _))
    · simp only [ite_eq_right hc]
      exact hC
  | close a n p =>
    obtain ⟨hai,hea,hA1,-⟩ := hch heq .close
    unfold Record.XcnAt
    rw [hpe, Record.wrapEs', Record.bandRows, Record.letterEs']
    simp only [dite_eq_left hi, heq]
    rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hea, dite_eq_left hai, Record.c1Ext, Record.rotExtLetterEs, hsome _ heq, Record.closeLetterEs]
    generalize (r.exprLegs K a).bind (fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = ocd
    generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
    rcases ocd with _ | cd <;> rcases oda with _ | da <;> dsimp only
    any_goals solve | simp
    exact xcn_both (((hA1 da rfl).pref _).mono (fun _ => List.mem_append_left _))
  | rotate a k =>
    obtain ⟨hai,hea,hA1,-⟩ := hch heq .rotate
    unfold Record.XcnAt
    rw [hpe, Record.wrapEs', Record.bandRows, Record.letterEs']
    simp only [dite_eq_left hi, heq]
    rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hea, dite_eq_left hai, Record.c1Ext, Record.rotExtLetterEs, hsome _ heq, Record.rotateLetterEs]
    generalize (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = oc
    generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
    rcases oc with _ | c <;> rcases oda with _ | da <;> dsimp only
    any_goals solve | simp
    exact xcn_both (xcn_rotate_pack c.1 o (hA1 da rfl))
  | _ =>
    unfold Record.XcnAt
    rw [Record.wrapEs', dite_eq_left hi, heq]
    exact ⟨fun _ _ => CrossLetterPack.empty, fun _ _ => CrossLetterPack.empty⟩


end SymPlGH.Paper.Section14Composite
