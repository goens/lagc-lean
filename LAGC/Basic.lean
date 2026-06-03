abbrev Var := Lean.Name

inductive ValType
  | bool
  | int
deriving DecidableEq, Inhabited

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

--instance : ToString Expr where toString
def Expr.toString : Expr → String
  | .var v => v.toString
  | @Expr.val τ t => match τ with
    | .bool => @ToString.toString Bool _ t
    | .int => @ToString.toString Int _ t
  | .binop op e₁ e₂ => toString e₁ ++ s!" {op} " ++ toString e₂

instance : ToString Expr where toString := Expr.toString

-- I have a hucnch this is not what they meant, they probably want to add star as a constructor
-- otherwise x + ⋆ is not an SExpr.
inductive SExpr
  | expr : Expr → SExpr
  | star : SExpr
 deriving DecidableEq

instance : ToString SExpr where toString
  | .expr e => e.toString
  | .star => "⋆"

def Expr.vars : Expr → List Var
  | .var v => [v]
  | .val _ => []
  | .binop _ e₁ e₂ => e₁.vars ++ e₂.vars

def SExpr.vars : SExpr → List Var
  | expr e => e.vars
  | star => []

abbrev SymbolicState := List (Var × SExpr)

def SymbolicState.update : SymbolicState → Var → SExpr → SymbolicState
  | σ, v, se => (v, se) :: σ

notation σ "[" v " ↦ " se "]" => SymbolicState.update σ v se
notation "⋆" => SExpr.star

/- Note that this is only a proper well-typed definition
 because all binary operations have ints as inputs, so
 all variables have to be ints. Otherwise there is no way
 to check if two variables are inconsistently typed (we
 would need some sort of typing context) -/
inductive Expr.WellTyped : Expr → ValType → Prop
  | var {x} {τ} :  WellTyped (Expr.var x) τ
  | val {τ} (v : τ.semantics) : WellTyped (@Expr.val τ v) τ
  | binop {op} {e₁ e₂} : WellTyped e₁ op.inType.1 → WellTyped e₂ op.inType.2 →
    WellTyped (.binop op e₁ e₂) op.outType

def Expr.decideWellTypedBool : Expr → ValType → Bool
  | .var _, _ => true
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
  | .star, _ => True -- also this is not right, symbolic values should be typed

instance {se : SExpr} {τ : ValType} : Decidable (se.WellTyped τ) :=
  match se with
  | .expr e => inferInstanceAs (Decidable <| e.WellTyped τ)
  | .star => isTrue (((fun a => a) ∘ fun a => a) trivial)

def Expr.IsWellTyped : Expr → Prop := fun e => ∃ τ, e.WellTyped τ

def SExpr.IsWellTyped : SExpr → Prop := fun se => ∃ τ, se.WellTyped τ

instance {e : Expr} : Decidable e.IsWellTyped :=
  if hint: e.WellTyped .int then isTrue ⟨.int, hint⟩ else
  if hbool : e.WellTyped .bool then isTrue ⟨.bool, hbool⟩ else
  isFalse (by intro ⟨τ, hcontra⟩; cases τ <;> simp_all)

instance (se : SExpr) : Decidable se.IsWellTyped :=
 match se with
   | .expr e => inferInstanceAs (Decidable e.IsWellTyped)
   | .star => isTrue ⟨.bool, trivial⟩

def SymbolicState.symbolicVars : SymbolicState → List Var
  | [] => []
  | (v, se)::σ' => match se with
    | .star => v :: (symbolicVars σ')
    | _ => symbolicVars σ'


-- #eval [1,2] ⊆ [1,2, 3] -- true
-- #eval [2, 2, 2, 1, 2] ⊆ [1,2, 3] --true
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

#eval SymbolicState.IsExtension [] [(`x, .star)]
#eval SymbolicState.IsExtension [(`x, .star)] [(`x, .star), (`x, SExpr.expr (@Expr.val .int 1))]
#eval SymbolicState.IsExtension [(`x, .star)] [(`x, .star), (`x, SExpr.expr (@Expr.val .int 1)), (`y, SExpr.expr (@Expr.val .int 2))]
#eval SymbolicState.IsExtension [(`x, .star)] [(`x, SExpr.expr (@Expr.val .int 1)), (`x, .star)]

theorem SymbolicState.dom_some {σ : SymbolicState} {v : Var} : v ∈ σ.dom → ∃ se, σ.lookup v = .some se := by
  intro hdom
  cases hlookup : σ.lookup v
  case some se => exists se
  case none =>
    exfalso
    simp [SymbolicState.dom] at hdom
    grind

def SymbolicState.get (σ : SymbolicState) {x : Var} : x ∈ σ.dom → SExpr := fun h =>
  match hlookup : σ.lookup x with
    | .some se => se
    | .none => absurd hlookup (by obtain ⟨se, hse⟩ := SymbolicState.dom_some h; rw [hse]; simp)

def SymbolicState.WellFormed (σ : SymbolicState) : Prop :=
  ∀ y, (hdom : y ∈ σ.dom) →  (∀ x ∈ (σ.get hdom).vars, x ∈ σ.symbolicVars)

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
#eval SymbolicState.WellFormed [(`x₀, SExpr.expr (Expr.binop .add `Y₀ `w₀)), (`Y₀, ⋆), (`w₀, 42), (`x₁, `Y₁)]
-- Example 2.7
#eval SymbolicState.WellFormed [(`x₀, SExpr.expr (Expr.binop .add `Y₀ 42)), (`Y₀, ⋆), (`w₀, 42), (`x₁, `Y₁), (`Y₁, ⋆)]

set_option linter.unusedVariables false in
def SymbolicState.Concrete (σ : SymbolicState) (hWF : σ.WellFormed) : Prop :=
  σ.symbolicVars = []

def BinOp.eval (op : BinOp) (v₁ : op.inType.1.semantics) (v₂ : op.inType.2.semantics) : op.outType.semantics := match op with
   | .eq => v₁ == v₂
   | .lt => decide <| @LT.lt Int _ v₁ v₂
   | .gt => decide <| @GT.gt Int _ v₁ v₂
   | .leq => decide <| @LE.le Int _ v₁ v₂
   | .geq => decide <| @GE.ge Int _ v₁ v₂
   | .add => Int.add v₁ v₂
   | .sub => Int.sub v₁ v₂
   | .mul => Int.mul v₁ v₂

structure SymbolicState.WellFormedAndTyped (σ : SymbolicState) : Prop where
  wellFormed : σ.WellFormed
  wellTyped : ∀ x : Var, (hx : x ∈ σ.dom) → (σ.get hx).IsWellTyped

def SymbolicState.decideWellTypedBool (σ : SymbolicState) : Bool :=
  σ.dom.attach.all (fun ⟨_, hx⟩ => (σ.get hx).IsWellTyped)

theorem SymbolicState.decideWellTypedBool_correct (σ : SymbolicState) :
  σ.decideWellTypedBool = true ↔ (∀ x : Var, (hx : x ∈ σ.dom) → (σ.get hx).IsWellTyped) := by
  constructor <;> simp_all [SymbolicState.decideWellTypedBool]

instance (σ : SymbolicState) : Decidable (∀ x : Var, (hx : x ∈ σ.dom) → (σ.get hx).IsWellTyped) :=
  match h : σ.decideWellTypedBool with
    | true => isTrue (σ.decideWellTypedBool_correct.mp h)
    | false => isFalse (by grind [SymbolicState.decideWellTypedBool_correct])

instance {σ : SymbolicState} : Decidable σ.WellFormedAndTyped :=
  if hWF : σ.WellFormed then
    if hWT : ∀ x : Var, (hx : x ∈ σ.dom) → (σ.get hx).IsWellTyped then
      isTrue {wellFormed := hWF, wellTyped := hWT}
    else
      isFalse (by grind [SymbolicState.WellFormedAndTyped])
  else isFalse (by grind [SymbolicState.WellFormedAndTyped])

def Expr.type : Expr → ValType
  | .var _ => default
  | @Expr.val τ _ => τ
  | .binop op _ _ => op.outType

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

def SExpr.type : SExpr → ValType
  | .expr e => e.type
  | .star => default

theorem SExpr.IsWellTyped_type {se : SExpr} : se.IsWellTyped → se.WellTyped se.type := by
  intro h
  cases se
  case expr e => apply Expr.IsWellTyped_type h
  case star => trivial

def SExpr.eval (σ : SymbolicState) : SExpr → SExpr
  | .star => .star
  | .expr (.val v) => .expr (.val v)
  | .expr (.var x) => match σ.lookup x with
    | .none => .expr (.var x)
    | .some .star => .expr (.var x)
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

/-
abbrev TypedSExpr τ := { se : SExpr // se.WellTyped τ}

partial def TypedSExpr.eval (σ : SymbolicState) (hWFT : σ.WellFormedAndTyped)
  (se_τ : Σ τ, TypedSExpr τ) (hVars : se_τ.snd.val.vars ⊆ σ.dom := by decide) :
  Σ τ', TypedSExpr τ' :=
  match hse : se_τ.snd.val with
  | .expr (.var x) =>
    have hdom : x ∈ σ.dom := (hVars (by rw [hse]; simp_all [SExpr.vars, Expr.vars]))
    if σ.get (x:=x) hdom = ⋆
     then Sigma.mk default ⟨(.expr (.var x)), Expr.WellTyped.var⟩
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
#eval SExpr.eval [(`x₀, SExpr.expr (Expr.binop .add `Y₀ 42)), (`Y₀, ⋆), (`w₀, 42), (`x₁, `Y₁), (`Y₁, ⋆)] (SExpr.expr (Expr.binop .add (Expr.binop .add `x₀ `Y₀) `Y₁))
