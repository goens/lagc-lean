import LAGC.Util

namespace LAGC


inductive ValType
  | bool
  | int
deriving DecidableEq, Inhabited

abbrev Var := Lean.Name × ValType

def ValType.semantics : ValType → Type
  | bool => Bool
  | int => Int

instance {t : ValType} : DecidableEq (t.semantics) := match t with
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .int => inferInstanceAs (DecidableEq Int)

inductive BinOp
  | eq | lt | gt | leq | geq | add | sub | mul
 deriving DecidableEq

 instance : ToString BinOp where toString
   | .eq => "="
   | .lt => "<"
   | .gt => ">"
   | .leq => "≤"
   | .geq => "≥"
   | .add => "+"
   | .sub => "-"
   | .mul => "*"

def BinOp.inType : BinOp → ValType × ValType
  | eq | lt | gt | leq | geq | add | sub | mul => (ValType.int,  ValType.int)

def BinOp.outType : BinOp → ValType
  | eq | lt | gt | leq | geq => ValType.bool
  | add | sub | mul => ValType.int

inductive Expr
  | var : Var → Expr
  | val : {t : ValType} → t.semantics → Expr
  | binop : BinOp → Expr → Expr → Expr
 deriving DecidableEq

def ValType.toString : ValType → String
  | .bool => "Bool" -- can't do \mathbb{B}
  | .int => "ℤ"

instance : ToString ValType where toString := ValType.toString

--instance : ToString Expr where toString
def Expr.toString : Expr → String
  | .var (v, t) => v.toString ++ " : " ++ t.toString
  | @Expr.val τ t => match τ with
    | .bool => @ToString.toString Bool _ t
    | .int => @ToString.toString Int _ t
  | .binop op e₁ e₂ => toString e₁ ++ s!" {op} " ++ toString e₂

instance : ToString Expr where toString := Expr.toString
def Expr.isVal (e : Expr) : Prop :=
  ∃ τ v, e = @Expr.val τ v

-- I have a hucnch this is not what they meant, they probably want to add star as a constructor
-- otherwise x + ⋆ is not an SExpr.
inductive SExpr
  | expr : Expr → SExpr
  | star : ValType → SExpr
 deriving DecidableEq

def SExpr.isExpr (se : SExpr) : Prop :=
  ∃ e, se = .expr e

def SExpr.isVal (se : SExpr) : Prop :=
  ∃ e, se = .expr e ∧ e.isVal

def SExpr.isStar (se : SExpr) : Prop :=
  ∃ τ, se = .star τ

instance {se : SExpr} : Decidable se.isStar :=
  match se with
  | .expr _ => isFalse (by simp [SExpr.isStar])
  | .star τ => isTrue (by exists τ)

instance : ToString SExpr where toString
  | .expr e => e.toString
  | .star τ => "⋆ : " ++ τ.toString

def Expr.vars : Expr → List Var
  | .var v => [v]
  | .val _ => []
  | .binop _ e₁ e₂ => e₁.vars ++ e₂.vars

def SExpr.vars : SExpr → List Var
  | expr e => e.vars
  | star _ => []

abbrev SymbolicState := List (Var × SExpr)

def SymbolicState.update : SymbolicState → Var → SExpr → SymbolicState
  | σ, v, se => (v, se) :: σ

notation σ "[" v " ↦ " se "]" => SymbolicState.update σ v se
notation "⋆ " τ  => SExpr.star τ

def SymbolicState.updateList (σ : SymbolicState) (updates : List (Var × SExpr)) :
  SymbolicState := match updates with
  | [] => σ
  | (v, e) :: rest => SymbolicState.updateList (σ[v ↦ e]) rest

inductive Expr.WellTyped : Expr → ValType → Prop
  | var {x} {τ} :  WellTyped (Expr.var (x, τ)) τ
  | val {τ} (v : τ.semantics) : WellTyped (@Expr.val τ v) τ
  | binop {op} {e₁ e₂} : WellTyped e₁ op.inType.1 → WellTyped e₂ op.inType.2 →
    WellTyped (.binop op e₁ e₂) op.outType

/- Inversion lemmas, because Lean can't generate them automatically -/
theorem Expr.WellTyped_var_inv {x τ τ'} : Expr.WellTyped (Expr.var (x, τ)) τ' → τ = τ' := by
  intro hwt
  cases hwt
  case var => rfl

theorem Expr.WellTyped_val_inv {τ τ'} {v : τ.semantics} : Expr.WellTyped (@Expr.val τ v) τ' → τ = τ' := by
  intro hwt
  cases hwt
  case val => rfl

theorem Expr.WellTyped_binop_inv {op e₁ e₂ τ} : Expr.WellTyped (.binop op e₁ e₂) τ → τ = op.outType ∧ WellTyped e₁ op.inType.1 ∧ WellTyped e₂ op.inType.2 := by
  intro hwt
  cases hwt
  case binop h1 h2 => exact ⟨rfl, h1, h2⟩

def Expr.decideWellTypedBool : Expr → ValType → Bool
  | .var (_, τ), τ' => τ == τ'
  | @Expr.val τ _, τ' => τ == τ'
  | .binop op e₁ e₂, τ => τ == op.outType
     && e₁.decideWellTypedBool op.inType.1 && e₂.decideWellTypedBool op.inType.2

theorem Expr.decideWellTypedBool_correct (e : Expr) (τ : ValType) :
  e.decideWellTypedBool τ = true ↔ e.WellTyped τ := by
    constructor
    case mp =>
      induction e generalizing τ
      any_goals grind [Expr.WellTyped, Expr.decideWellTypedBool]
    case mpr =>
      induction e generalizing τ
      any_goals grind [Expr.WellTyped, Expr.decideWellTypedBool]

instance {e : Expr} {τ : ValType} : Decidable (e.WellTyped τ) :=
  match h : e.decideWellTypedBool τ with
  | true => isTrue ((Expr.decideWellTypedBool_correct e τ).mp h)
  | false => isFalse (by grind [Expr.decideWellTypedBool_correct])

def SExpr.WellTyped : SExpr → ValType → Prop
  | .expr e, τ => e.WellTyped τ
  | .star τ, τ' => τ = τ'

instance {se : SExpr} {τ : ValType} : Decidable (se.WellTyped τ) :=
  match se with
  | .expr e => inferInstanceAs (Decidable <| e.WellTyped τ)
  | .star τ' => if h : τ = τ'
      then isTrue (by exact ((fun a => a) ∘ fun a => a) (id (Eq.symm h)))
      else isFalse (fun hcontra => Ne.elim (fun a => h (id (Eq.symm a))) hcontra)

def Expr.type : Expr → ValType
  | .var (_, τ) => τ
  | @Expr.val τ _ => τ
  | .binop op _ _ => op.outType


def SExpr.type : SExpr → ValType
  | .expr e => e.type
  | .star τ => τ


def Expr.IsWellTyped : Expr → Prop := fun e => ∃ τ, e.WellTyped τ
def SExpr.IsWellTyped : SExpr → Prop := fun se => ∃ τ, se.WellTyped τ

theorem Expr.type_unique {τ τ'} {e : Expr} : e.WellTyped τ → e.WellTyped τ' →
   τ = τ' := by
  intro hτ hτ'
  induction e <;> grind [Expr.WellTyped]

theorem SExpr.type_unique {τ τ'} (se : SExpr) : se.WellTyped τ → se.WellTyped τ' →
   τ = τ' := by
  intro hτ hτ'
  induction se <;> grind [SExpr.WellTyped, Expr.type_unique]

theorem Expr.IsWellTyped_type {e : Expr} : e.IsWellTyped → e.WellTyped e.type := by
  induction e
  case var => intro _; apply Expr.WellTyped.var
  case val _ _ => intro _; apply Expr.WellTyped.val
  case binop op τ₁ τ₂ ih₁ ih₂ =>
    intro ⟨τ', hwt⟩
    cases hwt
    case binop h₁ h₂ =>
      simp [Expr.type]
      exact Expr.WellTyped.binop h₁ h₂

theorem Expr.type_IsWellTyped {e : Expr} : e.WellTyped e.type → e.IsWellTyped := by
  intro h; exists e.type

theorem Expr.WellTyped_iff_IsWellTyped {e : Expr} : e.WellTyped e.type ↔ e.IsWellTyped :=
 ⟨fun h => type_IsWellTyped h, fun h => IsWellTyped_type h⟩

theorem SExpr.IsWellTyped_type {se : SExpr} : se.IsWellTyped → se.WellTyped se.type := by
  intro h
  cases se
  case expr e => apply Expr.IsWellTyped_type h
  case star => trivial

theorem SExpr.type_IsWellTyped {se : SExpr} : se.WellTyped se.type → se.IsWellTyped := by
  intro h; exists se.type

theorem SExpr.WellTyped_iff_IsWellTyped {se : SExpr} : se.WellTyped se.type ↔ se.IsWellTyped :=
 ⟨fun h => type_IsWellTyped h, fun h => SExpr.IsWellTyped_type h⟩

instance {e : Expr} : Decidable e.IsWellTyped :=
  if hint: e.WellTyped .int then isTrue ⟨.int, hint⟩ else
  if hbool : e.WellTyped .bool then isTrue ⟨.bool, hbool⟩ else
  isFalse (by intro ⟨τ, hcontra⟩; cases τ <;> simp_all)

instance (se : SExpr) : Decidable se.IsWellTyped :=
 match se with
   | .expr e => inferInstanceAs (Decidable e.IsWellTyped)
   | .star τ => isTrue ⟨τ, rfl⟩

#eval [1,2] ⊆ [1,2, 3] -- true
#eval [2, 2, 2, 1, 2] ⊆ [1,2, 3] --true
#eval [2, 2, 2, 1, 2] ⊆ [2, 3] --false

def SymbolicState.dom : SymbolicState → List Var
  | σ => σ.map Prod.fst

def SymbolicState.IsExtension : SymbolicState → SymbolicState → Prop
  | σ, σ' => ∀ x ∈ σ.dom, σ'.lookup x = σ.lookup x

def SymbolicState.decideIsExtensionBool (σ σ' : SymbolicState) : Bool :=
  σ.dom.all (fun v ↦ σ'.lookup v = σ.lookup v)

theorem SymbolicState.decideIsExtensionBool_correct (σ σ' : SymbolicState) :
  decideIsExtensionBool σ σ'= true ↔ IsExtension σ σ' := by
    constructor <;> simp_all [decideIsExtensionBool, IsExtension]

instance : DecidableRel SymbolicState.IsExtension :=
  fun σ σ' => match h : SymbolicState.decideIsExtensionBool σ σ' with
    | true => isTrue ((SymbolicState.decideIsExtensionBool_correct σ σ').mp h)
    | false => isFalse (by grind [SymbolicState.decideIsExtensionBool_correct])

instance : HasSubset SymbolicState where
   Subset := SymbolicState.IsExtension

instance {n} : OfNat ValType.int.semantics n where
  ofNat := Int.ofNat n

instance : Coe Lean.Name Var where coe v := (v, default)

#eval SymbolicState.IsExtension [] [(`x, .star .int)]
#eval SymbolicState.IsExtension [(`x, .star .int)] [(`x, .star .int), (`x, SExpr.expr (@Expr.val .int 1))]
#eval SymbolicState.IsExtension [(`x, .star .int)] [(`x, .star .int), (`x, SExpr.expr (@Expr.val .int 1)), (`y, SExpr.expr (@Expr.val .int 2))]
#eval SymbolicState.IsExtension [(`x, .star .int)] [(`x, SExpr.expr (@Expr.val .int 1)), (`x, .star .int)]

theorem SymbolicState.dom_some {σ : SymbolicState} {v : Var} : v ∈ σ.dom → ∃ se, σ.lookup v = .some se := by
  intro hdom
  cases hlookup : σ.lookup v
  case some se => exists se
  case none =>
    exfalso
    simp [SymbolicState.dom] at hdom
    grind

theorem SymbolicState.lookup_eq_some_dom {σ : SymbolicState} {x : Var} {se : SExpr} :
  σ.lookup x = some se → x ∈ σ.dom := by
    intro hlookup
    simp [SymbolicState.dom]
    exists se
    apply List.lookup_eq_some_mem hlookup

def SymbolicState.get (σ : SymbolicState) {x : Var} : x ∈ σ.dom → SExpr := fun h =>
  match hlookup : σ.lookup x with
    | .some se => se
    | .none => absurd hlookup (by obtain ⟨se, hse⟩ := SymbolicState.dom_some h; rw [hse]; simp)

def SymbolicState.vals : SymbolicState → List SExpr := fun σ =>
  σ.dom.attach.map (fun ⟨_, hdom⟩ => σ.get hdom)

-- Need to do it this way, otherwise [x ↦ e, x ↦ *] would still have x as a symbolic var.
def SymbolicState.symbolicVars : SymbolicState → List Var := fun σ =>
   let res := σ.dom.attach.filter
     (fun xdom : { x : Var // x ∈ σ.dom} => decide (σ.get xdom.property).isStar)
   res.map Subtype.val

theorem SymbolicState.update_dom_eq_cons (σ : SymbolicState) (x : Var) (se : SExpr) :
  (σ[x ↦ se]).dom = x :: σ.dom := by
    simp [SymbolicState.update, SymbolicState.dom]

theorem SymbolicState.update_in_dom (σ : SymbolicState) (x : Var) (se : SExpr) :
  x ∈ (σ[x ↦ se]).dom  := by
    simp [SymbolicState.update, SymbolicState.dom]

theorem SymbolicState.dom_update_dom_cons {σ : SymbolicState} {x x' : Var} {se : SExpr} :
  (hdom : x' ∈ σ.dom) → x ≠ x' → (σ.update x se).dom = x :: σ.dom := by
    intro hdom
    grind [SymbolicState.update_dom_eq_cons, SymbolicState.update, SymbolicState.dom]

theorem SymbolicState.dom_in_update_dom {σ : SymbolicState} {x x' : Var} {se : SExpr} :
  (hdom : x' ∈ σ.dom) → x' ∈ (σ.update x se).dom := by
    intro hdom
    grind [SymbolicState.update_dom_eq_cons, SymbolicState.update, SymbolicState.dom]

theorem SymbolicState.get_head (σ : SymbolicState) {x : Var} {se : SExpr} :
  (σ.update x se).get (σ.update_in_dom x se) = se := by
    grind [SymbolicState.update_dom_eq_cons, SymbolicState.update, SymbolicState.get]

theorem SymbolicState.get_tail {σ : SymbolicState} {x x' : Var} (se : SExpr) :
  (hdom : x' ∈ σ.dom) → x ≠ x' → (σ.update x se).get (σ.dom_in_update_dom hdom) = σ.get hdom := by
    intro hdom
    grind [SymbolicState.update_dom_eq_cons, SymbolicState.update, SymbolicState.get]

theorem SymbolicState.lookup_some_dom {σ : SymbolicState} {x : Var} {es : SExpr} :
  σ.lookup x = some es → x ∈ σ.dom := by
    intro hlookup
    simp [SymbolicState.dom]
    exists es
    apply List.lookup_eq_some_mem hlookup

theorem SymbolicState.lookup_some_star_symbolic_var {τ : ValType} {σ : SymbolicState}
  {x : Var} : σ.lookup x = some (.star τ) → x ∈ σ.symbolicVars := by
    intro hlookup
    induction σ generalizing τ
    case nil =>  simp at hlookup
    case cons hd tl ih =>
      simp [SymbolicState.symbolicVars]
      cases hhdval : hd.snd
      case expr e =>
         let (hdvar, hdval) := hd
         simp_all
         by_cases hdvar = x
         case pos hx => simp [hx, List.lookup] at hlookup
         case neg hx =>
           have hxbool : (x == hdvar) = false := by grind
           simp [List.lookup, hxbool] at hlookup
           specialize ih hlookup
           simp [symbolicVars] at ih
           obtain ⟨hdom, ihτ'⟩ := ih
           have hdomcons : x ∈ dom ((hdvar, SExpr.expr e) :: tl) := by solve_by_elim
           exists hdomcons
           have htail := SymbolicState.get_tail (SExpr.expr e) hdom hx
           simp [SymbolicState.update] at htail
           rw [htail]
           assumption
      case star τ' =>
        let (hdvar, hdval) := hd
        by_cases (x = hdvar)
        case pos h => grind only [= List.lookup_cons, dom, = List.map_cons, = List.mem_cons, get, SExpr.isStar]
        case neg h =>
          have hxbool : (x == hdvar) = false := by grind
          simp [List.lookup, hxbool] at hlookup
          grind only [dom, symbolicVars, = List.mem_map, = List.map_cons, = List.mem_cons, get,
            SExpr.isStar, = List.lookup_cons, = List.lookup_eq_none_iff]

theorem SymbolicState.symbolic_var_lookup_some_star {σ : SymbolicState}
  {x : Var} :  x ∈ σ.symbolicVars → ∃ τ, σ.lookup x = some (.star τ) := by
    intro hsymbolic
    induction σ
    case nil => grind only [symbolicVars, dom, = List.map_nil, = List.attach_nil, = List.filter_nil, ← List.not_mem_nil]
    case cons head tail ih =>
      cases hhd : head.snd
      case expr =>
        simp [symbolicVars] at hsymbolic
        grind only [dom, = List.mem_map, get, SExpr.isStar, = List.lookup_eq_none_iff]
      case star τ =>
        grind only [symbolicVars, dom, = List.mem_map, = List.lookup_cons, = List.map_cons,
          = List.attach_cons, = List.filter_cons, get, = List.lookup_eq_none_iff, = List.mem_filter,
          SExpr.isStar]

theorem SymbolicState.get_eq_lookup_some {σ : SymbolicState} {x : Var} {es : SExpr} :
  (hlookup : σ.lookup x = some es) → σ.get (SymbolicState.lookup_some_dom hlookup) = es := by
    induction σ generalizing x es
    case nil => simp
    case cons hd tl ih =>
      have (x', e') := hd
      by_cases hxx' : x = x' <;> simp [List.lookup, hxx'] <;> grind [SymbolicState.get]

def SymbolicState.WellFormed (σ : SymbolicState) : Prop :=
  ∀ y, (hdom : y ∈ σ.dom) →  (∀ x ∈ (σ.get hdom).vars, x ∈ σ.symbolicVars)

-- This was missing in the paper as an additional condition for wellformedness
def SExpr.ReducedIn (se : SExpr) (σ : SymbolicState) : Prop := match se with
  | .star _ => True
  | .expr (.val _) => True
  | .expr (.var x) => ∃ se, σ.lookup x = some se ∧ se.isStar
  | .expr (.binop _ e₁ e₂) => ReducedIn (.expr e₁) σ ∧ ReducedIn (.expr e₂) σ

def SymbolicState.Reduced (σ : SymbolicState) : Prop :=
  ∀ se, se ∈ σ.vals → se.ReducedIn σ

def SExpr.decide_ReducedInBool (se : SExpr) (σ : SymbolicState) : Bool := match se with
  | .star _ => true
  | .expr (.val _) => true
  | .expr (.var x) => match σ.lookup x with
    | .none => false
    | .some se => se.isStar
  | .expr (.binop _ e₁ e₂) => (SExpr.decide_ReducedInBool (.expr e₁) σ && SExpr.decide_ReducedInBool (.expr e₂) σ)

theorem SExpr.decide_ReducedInBool_correct {se : SExpr} {σ : SymbolicState} :
  SExpr.decide_ReducedInBool se σ = true ↔ se.ReducedIn σ := by
    constructor
    · intro hse
      fun_induction decide_ReducedInBool se σ
      all_goals grind [SExpr.ReducedIn, SExpr.decide_ReducedInBool]
    · intro hse
      fun_induction SExpr.ReducedIn se σ
      all_goals grind [SExpr.ReducedIn, SExpr.decide_ReducedInBool]

instance {se : SExpr} {σ : SymbolicState} : Decidable (se.ReducedIn σ) :=
  match h : SExpr.decide_ReducedInBool se σ with
    | true => isTrue (SExpr.decide_ReducedInBool_correct.mp h)
    | false => isFalse (by grind [SExpr.decide_ReducedInBool_correct])

def SymbolicState.decide_ReducedBool (σ : SymbolicState) : Bool :=
  σ.vals.all (fun se => SExpr.decide_ReducedInBool se σ)

theorem SymbolicState.decide_ReducedBool_correct (σ : SymbolicState) :
  σ.decide_ReducedBool = true ↔ σ.Reduced := by
    constructor
    · grind [SymbolicState.Reduced, SymbolicState.decide_ReducedBool, SExpr.decide_ReducedInBool_correct]
    · grind [SymbolicState.Reduced, SymbolicState.decide_ReducedBool, SExpr.decide_ReducedInBool_correct]

instance (σ : SymbolicState) : Decidable σ.Reduced :=
  match h : σ.decide_ReducedBool with
    | true => isTrue ((SymbolicState.decide_ReducedBool_correct σ).mp h)
    | false => isFalse (by grind [SymbolicState.decide_ReducedBool_correct])

def SymbolicState.decideWellFormedBool (σ : SymbolicState) : Bool :=
  σ.dom.attach.all (fun ⟨_,hdom⟩ ↦ (σ.get hdom).vars.all (· ∈ σ.symbolicVars))

theorem SymbolicState.decideWellFormedBool_correct (σ : SymbolicState) :
  σ.decideWellFormedBool = true ↔ σ.WellFormed := by
  constructor <;> simp_all [decideWellFormedBool, WellFormed]

instance {σ : SymbolicState} : Decidable σ.WellFormed :=
  match h : σ.decideWellFormedBool with
    | true => isTrue ((SymbolicState.decideWellFormedBool_correct σ).mp h)
    | false => isFalse (by grind [SymbolicState.decideWellFormedBool_correct])

instance : Coe Var Expr where coe v := Expr.var v
instance : Coe Expr SExpr where coe e := SExpr.expr e

instance {n} : OfNat Expr n where ofNat := @Expr.val .int (Int.ofNat n)
instance {n} : OfNat SExpr n where ofNat := SExpr.expr <| @Expr.val .int (Int.ofNat n)

-- Example 2.5
#eval SymbolicState.WellFormed [(`x₀, SExpr.expr (Expr.binop .add `Y₀ `w₀)), (`Y₀, ⋆ .int), (`w₀, 42), (`x₁, `Y₁)]
-- Example 2.7
#eval SymbolicState.WellFormed [(`x₀, SExpr.expr (Expr.binop .add `Y₀ 42)), (`Y₀, ⋆ .int), (`w₀, 42), (`x₁, `Y₁), (`Y₁, ⋆ .int)]

structure SymbolicState.WellFormedAmmended (σ : SymbolicState) : Prop where
  wellFormed : σ.WellFormed
  wellTyped : ∀ xτ : Var, (hx : xτ ∈ σ.dom) → (σ.get hx).WellTyped xτ.2
  reduced : σ.Reduced

structure SymbolicState.Concrete (σ : SymbolicState) : Prop  where
  wf : σ.WellFormedAmmended
  noSymbolic : σ.symbolicVars = []

theorem SymbolicState.wf_lookup_lookup {σ : SymbolicState} {x x' : Var}
  {se : SExpr} : σ.WellFormed → σ.lookup x = some (.expr <| .var x') →
  σ.lookup x' = some se  → se.isStar := by
    intro hwf hlookup1 hlookup2
    cases se
    case star τ => exists τ
    case expr e =>
      have hdom : x ∈ σ.dom := SymbolicState.lookup_some_dom hlookup1
      specialize hwf x hdom x'
      rw [SymbolicState.get_eq_lookup_some hlookup1] at hwf
      simp [SExpr.vars, Expr.vars] at hwf
      have ⟨_, hlookupstar⟩ := SymbolicState.symbolic_var_lookup_some_star hwf
      simp [hlookup2] at hlookupstar

def BinOp.eval (op : BinOp) (v₁ : op.inType.1.semantics) (v₂ : op.inType.2.semantics) : op.outType.semantics := match op with
   | .eq => v₁ == v₂
   | .lt => decide <| @LT.lt Int _ v₁ v₂
   | .gt => decide <| @GT.gt Int _ v₁ v₂
   | .leq => decide <| @LE.le Int _ v₁ v₂
   | .geq => decide <| @GE.ge Int _ v₁ v₂
   | .add => Int.add v₁ v₂
   | .sub => Int.sub v₁ v₂
   | .mul => Int.mul v₁ v₂


def SymbolicState.decideWellTypedBool (σ : SymbolicState) : Bool :=
  σ.dom.attach.all (fun ⟨xτ, hx⟩ => (σ.get hx).WellTyped xτ.2)

theorem SymbolicState.decideWellTypedBool_correct (σ : SymbolicState) :
  σ.decideWellTypedBool = true ↔ (∀ xτ : Var, (hx : xτ ∈ σ.dom) → (σ.get hx).WellTyped xτ.2) := by
  constructor <;> simp_all [SymbolicState.decideWellTypedBool]

instance (σ : SymbolicState) : Decidable (∀ xτ : Var, (hx : xτ ∈ σ.dom) → (σ.get hx).WellTyped xτ.2) :=
  match h : σ.decideWellTypedBool with
    | true => isTrue (σ.decideWellTypedBool_correct.mp h)
    | false => isFalse (by grind [SymbolicState.decideWellTypedBool_correct])

def SExpr.eval (σ : SymbolicState) : SExpr → SExpr
  | .star τ => .star τ
  | .expr (.val v) => .expr (.val v)
  | .expr (.var x) => match σ.lookup x with
    | .none => .expr (.var x)
    | .some (.star _) => .expr (.var x)
    | .some se => se
  | .expr (.binop op e₁ e₂) => match SExpr.eval σ e₁, SExpr.eval σ e₂ with
    | .expr e₁', .expr e₂'  => match e₁', e₂' with
      | @Expr.val τ₁ v₁, @Expr.val τ₂ v₂ =>
        if h : τ₁ = op.inType.1 ∧ τ₂ = op.inType.2 then
          .expr (.val (op.eval (h.1 ▸ v₁) (h.2 ▸ v₂)))
        else
          .expr (.binop op e₁ e₂)
      | _, _ => .expr (.binop op e₁' e₂')
    | _, _ => .expr (.binop op e₁ e₂)

theorem SExpr.eval_binop_out {σ : SymbolicState} {op : BinOp} {e₁ e₂ : Expr} {τ} :
  (SExpr.eval σ (.expr (.binop op e₁ e₂))).WellTyped τ → τ = op.outType := by
    intro hwt
    cases SExpr.eval σ e₁ <;> cases SExpr.eval σ e₂
    case expr.expr e₁' e₂' =>
      cases e₁' <;> cases e₂' <;> simp [SExpr.eval] at hwt
      all_goals grind [Expr.WellTyped, SExpr.WellTyped]
    all_goals grind [SExpr.eval, Expr.WellTyped, SExpr.WellTyped]

abbrev TypedSExpr τ := { se : SExpr // se.WellTyped τ}
/-
partial def TypedSExpr.eval (σ : SymbolicState) (hWFT : σ.WellFormedAndTyped)
  (se_τ : Σ τ, TypedSExpr τ) (hVars : se_τ.snd.val.vars ⊆ σ.dom := by decide) :
  Σ τ', TypedSExpr τ' :=
  match hse : se_τ.snd.val with
  | .expr (.var (x, τ)) =>
    have hdom : (x, τ) ∈ σ.dom := (hVars (by rw [hse]; simp_all [SExpr.vars, Expr.vars]))
    if σ.get (x:=x) hdom = ⋆ τ
     then Sigma.mk τ ⟨(.expr (.var x)), Expr.WellTyped.var⟩
     else
       let res := σ.get (x:=x) hdom
       Sigma.mk res.type ⟨res, res.IsWellTyped_type <| hWFT.wellTyped x hdom⟩
  | .expr (.val _) => se_τ
  | .expr (.binop op e₁ e₂) =>
     have he₁ : e₁.WellTyped op.inType.fst := by
       have hwt := se_τ.snd.property
       generalize hτ₁ : se_τ.fst = τ₁
       rw [hse, hτ₁] at hwt
       cases hwt
       case binop hfst hsnd => trivial
     have he₂ : e₂.WellTyped op.inType.snd := by
       have hwt := se_τ.snd.property
       generalize hτ₂ : se_τ.fst = τ₂
       rw [hse, hτ₂] at hwt
       cases hwt
       case binop hfst hsnd => trivial
    have hdom₁ : (SExpr.expr e₁).vars ⊆ σ.dom := by
      rw [hse] at hVars
      simp [Expr.vars, SExpr.vars] at hVars
      exact hVars.1
    have hdom₂ : (SExpr.expr e₂).vars ⊆ σ.dom := by
      rw [hse] at hVars
      simp [Expr.vars, SExpr.vars] at hVars
      exact hVars.2
     match h₁ : eval σ hWFT (Sigma.mk op.inType.fst ⟨SExpr.expr e₁, he₁⟩) hdom₁, h₂ : eval σ hWFT (Sigma.mk op.inType.snd ⟨SExpr.expr e₂, he₂⟩) hdom₂  with
    | Sigma.mk τ₁ ⟨.expr (@Expr.val τ₁' v₁), hwt₁⟩, Sigma.mk τ₂ ⟨.expr (@Expr.val τ₂' v₂), hwt₂⟩ =>
      have hτ₁ : τ₁' = op.inType.fst := by sorry -- this is not true in general, since well-typed does not work with vars
      have hτ₂ : τ₂' = op.inType.snd := by sorry -- this is not true in general, since well-typed does not work with vars
      ⟨op.outType, SExpr.expr <| Expr.val <| op.eval (hτ₁ ▸ v₁) (hτ₂ ▸ v₂), (by simp [SExpr.WellTyped]; apply Expr.WellTyped.val)⟩
    | _, _ => se_τ
  | .star => Sigma.mk default ⟨.star, trivial⟩

def SExpr.eval (σ : SymbolicState)  (se : SExpr) (hWFT : σ.WellFormedAndTyped := by decide) (hWT : se.IsWellTyped := by decide) (hVars : se.vars ⊆ σ.dom := by decide) : SExpr :=
  TypedSExpr.eval σ hWFT (Sigma.mk se.type ⟨se, se.IsWellTyped_type hWT⟩) hVars |>.2
-/

-- Example 2.9
#eval SExpr.eval [(`x₀, SExpr.expr (Expr.binop .add `Y₀ 42)), (`Y₀, ⋆ .int), (`w₀, 42), (`x₁, `Y₁), (`Y₁, ⋆ .int)] (SExpr.expr (Expr.binop .add (Expr.binop .add `x₀ `Y₀) `Y₁))

theorem eval_wellTyped {τ} {σ : SymbolicState} (hWFT : σ.WellFormedAmmended) (se : SExpr) (hWT : se.WellTyped τ) :
  (se.eval σ).WellTyped τ := by
    induction se
    case expr e =>
      induction e generalizing τ
      case var vτ' =>
        simp [SExpr.WellTyped, SExpr.eval]
        cases hlookup : List.lookup vτ' σ
        case none => apply hWT
        case some se' =>
          cases se'
          case expr e' =>
            have hdom : vτ' ∈ σ.dom := by
              simp [SymbolicState.dom]
              exists SExpr.expr e'
              exact List.lookup_eq_some_mem  hlookup
            simp
            have hwt := hWFT.wellTyped vτ' hdom
            rw [SymbolicState.get_eq_lookup_some hlookup] at hwt
            simp [SExpr.WellTyped] at hwt
            suffices τ = vτ'.snd by rw [this]; exact hwt
            simp [SExpr.WellTyped] at hWT
            exact (Expr.WellTyped_var_inv hWT).symm
          case star τ' =>
            simp
            have hdom : vτ' ∈ σ.dom := by
              simp [SymbolicState.dom]
              exists SExpr.star τ'
              exact List.lookup_eq_some_mem  hlookup
            have hwt := hWFT.wellTyped vτ' hdom
            rw [SymbolicState.get_eq_lookup_some hlookup,  Expr.WellTyped_var_inv hWT] at hwt
            simp [SExpr.WellTyped] at hwt
            rw [← hwt]
            suffices vτ'.snd = τ' by rw [← this]; exact Expr.WellTyped.var
            induction hWFT <;>
              grind only [SymbolicState.get, = List.lookup_eq_none_iff, SExpr.WellTyped]
      case val τ' v =>
        simp [SExpr.WellTyped, SExpr.eval]
        suffices τ = τ' by rw [this]; apply Expr.WellTyped.val
        exact Expr.WellTyped_val_inv hWT |>.symm
      case binop op e₁ e₂ ih₁ ih₂ =>
         have ⟨hout, h₁, h₂⟩ := Expr.WellTyped_binop_inv hWT
         specialize ih₁ h₁
         specialize ih₂ h₂
         rw [hout]
         cases he₁ : SExpr.eval σ e₁ <;> cases he₂ : SExpr.eval σ e₂
         case expr.expr e₁' e₂' =>
           cases hval₁ : e₁' <;> cases hval₂ : e₂'
           case val.val τ₁ t₁ τ₂ t₂ =>
             have hτ₁ : τ₁ = op.inType.fst := by
               rw [he₁, hval₁] at ih₁
               simp [SExpr.WellTyped] at ih₁
               exact Expr.WellTyped_val_inv ih₁
             have hτ₂ : τ₂ = op.inType.snd := by
               rw [he₂, hval₂] at ih₂
               simp [SExpr.WellTyped] at ih₂
               exact Expr.WellTyped_val_inv ih₂
             simp [SExpr.eval, he₁, he₂, hval₁, hval₂, hτ₁, hτ₂, SExpr.WellTyped]
             apply Expr.WellTyped.val
           all_goals
             simp [SExpr.eval, he₁, he₂, hval₁, hval₂, SExpr.WellTyped]
             rw [he₁, hval₁] at ih₁
             rw [he₂, hval₂] at ih₂
             apply Expr.WellTyped.binop ih₁ ih₂
         case expr.star e₁' =>
           simp [SExpr.eval, he₁, he₂, SExpr.WellTyped]
           exact Expr.WellTyped.binop h₁ h₂
         case star.expr e₂' =>
           simp [SExpr.eval, he₁, he₂, SExpr.WellTyped]
           exact Expr.WellTyped.binop h₁ h₂
         case star.star =>
           simp [SExpr.eval, he₁, he₂, SExpr.WellTyped]
           exact Expr.WellTyped.binop h₁ h₂
    case star τ' =>
      simp [SExpr.WellTyped, SExpr.eval]
      assumption

def Expr.eval (σ : SymbolicState) : Expr → SExpr := fun e => SExpr.eval σ (.expr e)

abbrev BooleanExpr := { e : Expr // e.WellTyped ValType.bool }
abbrev IntExpr := { e : Expr // e.WellTyped ValType.int }

-- Note: I think this is wrong, it's missing a condition, not going to spend more time on it for now.
/-
theorem BooleanExpr.concrete_eval_val {σ : SymbolicState} (hconcrete : σ.Concrete)
   (e : BooleanExpr) (hvars : e.val.vars ⊆ σ.dom) : (e.val.eval σ).isVal := by
     have ⟨e', hbool⟩ := e
     simp [Expr.eval]
     generalize hse : SExpr.expr e' = se
     fun_induction SExpr.eval σ se
     case case1 => contradiction
     case case2 => grind [SExpr.isVal, Expr.isVal]
     case case3 x hlookup =>
       simp  at hse
       have hdom : x ∈ σ.dom := by
         apply hvars
         simp [hse, Expr.vars]
       have ⟨_, hcontra⟩ := SymbolicState.dom_some hdom
       simp [hcontra] at hlookup
     case case4 vτ τ' hlookup =>
       have hconcrete' := hconcrete.noSymbolic
       have hcontra := SymbolicState.lookup_some_star_symbolic_var hlookup
       simp [hconcrete'] at hcontra
     case case5 xτ' se' ih hlookup =>
      have hdomxτ' : xτ' ∈ σ.dom := by grind [= Expr.vars, = SymbolicState.dom]
      cases hse' : se'
      case star _ => solve_by_elim
      case expr e'' =>
        cases he'' : e''
        case var xτ'' =>
          subst hse'
          subst he''
          have hse'star : se'.isStar := by
            apply σ.wf_lookup_lookup hconcrete.wf.wellFormed hse hlookup
          -- contradiction to Concrete
          have hxτ'symbolic : xτ' ∈ σ.symbolicVars := by
            simp [SymbolicState.symbolicVars]
            exists hdomxτ'
            grind [= Expr.vars, = SymbolicState.dom, = SExpr.isStar]
          grind [= Expr.vars, = SymbolicState.dom, = SExpr.isStar, = SymbolicState.symbolicVars,
            = SExpr.isVal]

        case val => simp [SExpr.isVal, Expr.isVal]
        case binop op e₁ e₂ =>
          have hreduced := hconcrete.wf.reduced (SExpr.expr (Expr.binop op e₁ e₂))

     case case6  op e₁ e₂ τ₁ val₁ τ₂ val₂ hτs he₁ he₂ ih₁ ih₂ =>
       grind only [SExpr.isVal, Expr.isVal]
     case case7 op e₁ e₂ τ₁ val₁ τ₂ se₂ hτs he₁ ih₁ ih₂ fao =>
       sorry
     case case8 op e₁ e₂  hτs he₁ ih₁ ih₂ =>
      sorry
     case case9 op e₁  =>
      sorry
-/
end LAGC
