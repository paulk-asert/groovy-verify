/*
 * SPDX-License-Identifier: Apache-2.0
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */
package cases

import static cases.CaseDsl.*

/** 'P551 string components' — Phase 551: a record parameter's String component, as read, is shown in the
 *  counterexample (`m.whom = "x"`) where Phase 543 shows an int or boolean one. A Pekko handler has no failing call to
 *  carry the value, so a reply obligation missed under a string guard showed no values at all. And a class parameter's
 *  String property the model fixed is built into the failing call (`f(new B(whom: "z"))`): it was left out, so the call
 *  passed. */
class G592_p551_string_components {

    /** The one-line capability description for this group — harvested into catalog.json (see Harvester). */
    static final String DESCRIPTION = 'A record parameter\'s String component shows in the counterexample as the text the model gives it, and a class parameter\'s String property is built into the failing call.'

    static final String G = 'P551 string components'
    static final String PK = 'import org.apache.pekko.actor.typed.*\nimport org.apache.pekko.actor.typed.javadsl.*\n' +
        'import org.apache.pekko.actor.typed.javadsl.ActorContext\n'
    static final String NO_REPLY = 'onAsk may return without a reply on m.replyTo (pekko pack)'

    /** A handler that returns without replying where {@code guard} holds. */
    static String handler(String guard) { HDR + PK + """@TypeChecked(extensions = 'verification.VerifyChecker')
class T extends AbstractBehavior<Ask> {
    T(ActorContext<Ask> context) { super(context) }
    @Override
    Receive<Ask> createReceive() { newReceiveBuilder().onMessage(Ask, this::onAsk).build() }
    private Behavior<Ask> onAsk(Ask m) {
        if ($guard) return this
        m.replyTo.tell(1)
        this
    }
}
record Ask(int n, String whom, ActorRef<Integer> replyTo) {}
""" }

    /** A method whose @Ensures fails where {@code guard} holds over a record parameter. */
    static String ensures(String guard) { HDR + """@TypeChecked(extensions = 'verification.VerifyChecker')
class C {
    @Requires({ r != null })
    @Ensures({ result != 0 })
    static int f(R r) { if ($guard) return 0; 1 }
}
record R(int n, String whom) {}
""" }

    /** A method whose @Ensures fails where {@code guard} holds over a final class parameter. */
    static String klass(String guard, String init = '') { HDR + """@TypeChecked(extensions = 'verification.VerifyChecker')
class C {
    @Requires({ b != null })
    @Ensures({ result != 0 })
    static int f(B b) { if ($guard) return 0; 1 }
}
final class B { String whom$init; int n }
""" }

    static final List<Map> CASES = [
        [group: G, name: 'a class parameter\'s String property is built into the failing call',
         expect: ['counterexample: b.whom = "z"', 'fails on: f(new B(whom: "z"))'], src: klass("b.whom == 'z'")],
        [group: G, name: '… with an int one',
         expect: 'fails on: f(new B(n: 7, whom: "q"))', src: klass("b.n == 7 && b.whom == 'q'")],
        [group: G, name: '… a length the model fixed',
         expect: 'fails on: f(new B(whom: "ABCD"))', src: klass('b.whom != null && b.whom.size() > 3')],
        [group: G, name: '… non-null with no text, the empty string',
         expect: "fails on: f(new B(whom: ''))", src: klass('b.whom != null')],
        [group: G, name: '… null, by default', expect: 'fails on: f(new B())', src: klass('b.whom == null')],
        [group: G, name: '… null, over an initializer',
         expect: 'fails on: f(new B(whom: null))', src: klass('b.whom == null', " = 'x'")],
        [group: G, name: 'a reply missed under a string equality shows the component',
         expect: [NO_REPLY, 'counterexample: m.whom = "x"'], src: handler("m.whom == 'x'")],
        [group: G, name: '… under a string length',
         expect: [NO_REPLY, 'counterexample: m.whom = "'], src: handler('m.whom.size() > 40')],
        [group: G, name: '… and an int guard still shows the int',
         expect: [NO_REPLY, 'counterexample: m.n = 41'], refute: 'm.whom =', src: handler('m.n > 40')],
        [group: G, name: 'a null component is no text',
         expect: NO_REPLY, refute: 'm.whom = "', src: handler('m.whom == null')],
        [group: G, name: 'a postcondition refuted under a string component shows it',
         expect: ['Cannot prove postcondition of f', 'counterexample: r.whom = "y"'], src: ensures("r.whom == 'y'")],
        [group: G, name: '… but builds no call from it',
         expect: 'counterexample: r.whom = "y"', refute: 'fails on', src: ensures("r.whom == 'y'")],
        [group: G, name: 'the blog\'s greeter skipping a long name shows the name', src: HDR + '''import org.apache.pekko.actor.typed.ActorRef
import org.apache.pekko.actor.typed.Behavior
import org.apache.pekko.actor.typed.javadsl.AbstractBehavior
import org.apache.pekko.actor.typed.javadsl.ActorContext
import org.apache.pekko.actor.typed.javadsl.Behaviors
import org.apache.pekko.actor.typed.javadsl.Receive
@TypeChecked(extensions = 'verification.VerifyChecker')
class HelloWorld extends AbstractBehavior<Greet> {

    static record Greet(String whom, ActorRef<Greeted> replyTo) {}
    static record Greeted(String whom, ActorRef<Greet> from) {}

    static Behavior<Greet> create() {
        Behaviors.<Greet>setup(HelloWorld::new)
    }

    private HelloWorld(ActorContext<Greet> context) {
        super(context)
    }

    @Override
    Receive<Greet> createReceive() {
        newReceiveBuilder().onMessage(Greet.class, this::onGreet).build()
    }

    private Behavior<Greet> onGreet(Greet command) {
        if (command.whom.size() > 40) return this  // too long to greet
        context.log.info "Hello \\$command.whom!"
        command.replyTo.tell(new Greeted(command.whom, context.self))
        this
    }
}
''', expect: ['onGreet may return without a reply on command.replyTo (pekko pack)', 'counterexample: command.whom = "']],
    ]
}
